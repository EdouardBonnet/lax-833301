import Lax833301Proofs.TableScan
import Lax429075.Encoding

/- Adapted from Édouard Bonnet’s lax-956329, revision b28034e, under the Apache License 2.0. -/

namespace Lax833301Proofs.ListReader

open Lax429075.Encoding Lax434930.PolynomialTime Lax833301.Instances
open WordTables TableScan
open Lax323828Proofs.PCPFoundation.Complexity

variable {A X : Type} {code : A → Word} {enc : X → Word}

/-- A prefix can be skipped from any word beginning with its encoding. -/
def Sized (code : A → Word) : Prop := ∀ {Y : Type} {key : Y → Word} {a : Y → A} {tail : Y → Word},
  Writes key (fun y => code (a y) ++ tail y) → Reads key (fun y => (code (a y)).length)

def entries (code : A → Word) (xs : List A) := xs.map (fun a => true :: code a)
def suffix (code : A → Word) (xs : List A) (tail : Word) (j : ℕ) :=
  ((entries code xs).drop j).flatten ++ (false :: tail)

private theorem format (xs : List A) (tail : Word) : encodeList code xs ++ tail = suffix code xs tail 0 := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp [encodeList,suffix,entries,List.append_assoc] at ih ⊢; exact ih

private theorem hit (xs : List A) (tail : Word) {j : ℕ} (valid : j < xs.length) :
    suffix code xs tail j = true :: (code xs[j] ++ suffix code xs tail (j+1)) := by
  have lt : j < (entries code xs).length := by simpa [entries] using valid
  unfold suffix
  conv_lhs => rw [List.drop_eq_getElem_cons lt,List.flatten_cons,List.append_assoc]
  simp [entries]

private theorem bit (xs : List A) (tail : Word) (j : ℕ) : bitOf (suffix code xs tail j) 0 = true ↔ j < xs.length := by
  by_cases lt : j < xs.length
  · simp [hit xs tail lt,bitOf,lt]
  · have le : (entries code xs).length ≤ j := by simpa [entries] using Nat.le_of_not_gt lt
    simp [suffix,List.drop_eq_nil_of_le le,bitOf,lt]

variable {xs : X → List A} {tail : X → Word} {j : X → ℕ}

private theorem offset (lengths : Sized code) (input : Writes enc (fun x => encodeList code (xs x) ++ tail x))
    (idx : Reads enc j) : Reads enc (fun x => before (entries code (xs x)) (j x)) := by
  let state (x : X) (k : ℕ) := before (entries code (xs x)) k
  have main : Writes enc (fun x => (entries code (xs x)).flatten ++ false :: tail x) :=
    word_congr input fun x => format _ _
  apply scan (state := state) idx main.length (Reads.const 0)
  · intro x k _
    have eq := congrArg (fun z : List Word => z.flatten.length) (List.take_append_drop k (entries code (xs x)))
    simp only [List.flatten_append,List.length_append] at eq
    change ((entries code (xs x)).take k).flatten.length ≤ _
    simp only [List.length_append]
    omega
  let key (z : Row j) := register (enc z.1) (state z.1 z.2.val)
  have src : Writes key (fun z => enc z.1) := source
  have pos : Reads key (fun z => state z.1 z.2.val) := cursor
  have rest : Writes key (fun z : Row j => suffix code (xs z.1) (tail z.1) z.2.val) :=
    array_suffix (words_comp main src) pos
  have flag := (rest.bit (Reads.const 0)).congr (fun z => bit _ _ _)
  apply chooseOn flag
  · let H := {z : Row j // z.2.val < (xs z.1).length}
    let get (z : H) := z.val
    have next : Writes (fun y => key (get y)) (fun z : H => code ((xs z.val.1)[z.val.2.val]'(z.property)) ++
        suffix code (xs z.val.1) (tail z.val.1) (z.val.2.val+1)) := by
      apply word_congr ((restrictWord (u := get) rest).drop (Reads.const 1))
      intro z
      dsimp [get]; rw [hit _ _ z.property]; rfl
    apply num_congr (((restrictNum (u := get) pos).add (Reads.const 1)).add (lengths next))
    intro z
    have lt : z.val.2.val < (entries code (xs z.val.1)).length := by simpa [entries] using z.property
    dsimp [get,state,before]
    rw [List.take_succ_eq_append_getElem lt]
    simp [entries,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
  · apply num_congr (restrictNum (u := Subtype.val) pos)
    intro z
    have le : (entries code (xs z.val.1)).length ≤ z.val.2.val := by simpa [entries] using Nat.le_of_not_gt z.property
    simp only [state,before,List.take_of_length_le le,List.take_of_length_le (le.trans (Nat.le_succ _))]

private theorem available (lengths : Sized code) (input : Writes enc (fun x => encodeList code (xs x) ++ tail x))
    (idx : Reads enc j) : Writes enc (fun x => suffix code (xs x) (tail x) (j x)) :=
  array_suffix (word_congr input fun x => format _ _) (offset lengths input idx)

private theorem length_le (xs : List A) : xs.length ≤ (encodeList code xs).length := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [encodeList,List.length_cons,List.length_append]; omega

private theorem negate {p : X → Prop} (h : Tests enc p) : Tests enc (fun x => ¬p x) := by
  obtain ⟨q,hq,e⟩ := h
  exact ⟨_,hq.not,fun x => not_congr (e x)⟩

theorem listLength (lengths : Sized code) (input : Writes enc (fun x => encodeList code (xs x) ++ tail x)) :
    Reads enc (fun x => (xs x).length) := by
  let n := fun x => (encodeList code (xs x) ++ tail x).length+1
  have lt (x : X) : (xs x).length < n x := by
    have := length_le (code := code) (xs x)
    simp only [n,List.length_append]; omega
  have win := available lengths input.lift (Reads.index n enc)
  have flag := (win.bit (Reads.const 0)).congr (fun z => bit _ _ _)
  exact findIndex (input.length.add (Reads.const 1)) (negate flag) lt (fun _ => lt_irrefl _)
    (fun _ _ h => fun nh => nh h)

theorem listSized (lengths : Sized code) : Sized (encodeList code) := by
  intro Y key a tail input
  have idx := listLength lengths input
  apply num_congr ((offset lengths input idx).add (Reads.const 1))
  intro x
  have e := congrArg List.length (format (code := code) (a x) [])
  have len : (entries code (a x)).length = (a x).length := by simp [entries]
  unfold before
  rw [← len,List.take_length]
  simpa [suffix] using e.symm

theorem field (lengths : Sized code) (input : Writes enc (fun x => encodeList code (xs x) ++ tail x))
    {i : (x : X) → Fin (xs x).length} (idx : Reads enc (fun x => (i x).val)) :
    Writes enc (fun x => code ((xs x)[i x]) ++ suffix code (xs x) (tail x) ((i x).val+1)) := by
  apply word_congr ((available lengths input idx).drop (Reads.const 1))
  intro x; rw [hit _ _ (i x).isLt]; rfl

end Lax833301Proofs.ListReader
