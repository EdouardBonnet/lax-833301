import Lax833301Proofs.PackingReductions.Cert.Language
import Lax833301Proofs.Enumeration
import Lax833301Proofs.ListReader

namespace Lax833301Proofs.PackingMachine

open Lax434930.PolynomialTime Lax323828Proofs.PCPFoundation.Complexity Lax429075.Encoding
open PackingReductions.Cert WordTables TableScan Enumeration ListReader

variable {X A B : Type} {k : X → Word}

/-- Encode naturals in unary. The pair and list formats agree with the
registered CNF encoding when the type is a list of lists of literals. -/
def encode : (t : Ty) → t.denote → Word
  | .nat,n => numeral n
  | .bool,b => [b]
  | .pair a b,(x,y) => encode a x ++ encode b y
  | .list a,l => encodeList (encode a) l

private theorem wordPrefix {a b : X → Word} (input : Writes k (fun x => a x ++ b x))
    (n : Reads k (fun x => (a x).length)) : Writes k a := by
  obtain ⟨f,hf,e⟩ := input
  obtain ⟨g,hg,t⟩ := n
  exact ⟨_,Cobham.takeLenFn_mem_FP hg.mem_FP hf,fun x => by simp only [List.length_replicate,e,t,List.take_left]⟩

theorem sized (t : Ty) : Sized (encode t) := by
  induction t with
  | nat =>
    intro Y key a tail src
    simpa only [encode,numeral,encodeNat,List.length_append,List.length_replicate,List.length_singleton] using
      (readNumeral src).add (Reads.const 1)
  | bool => intro Y key a tail src; exact Reads.const 1
  | pair a b ha hb =>
    intro Y key v tail src
    have first := word_congr src (fun y => List.append_assoc ..)
    have left := ha first
    have right := hb (bits first left)
    exact num_congr (left.add right) (fun y => List.length_append.symm)
  | list a ih => exact listSized ih

theorem fst {a b : Ty} {v : X → (Ty.pair a b).denote} (h : Writes k (fun x => encode (.pair a b) (v x))) :
    Writes k (fun x => encode a (v x).1) := wordPrefix h (sized a h)

theorem snd {a b : Ty} {v : X → (Ty.pair a b).denote} (h : Writes k (fun x => encode (.pair a b) (v x))) :
    Writes k (fun x => encode b (v x).2) := bits h (sized a h)

theorem natural {n : X → ℕ} (h : Writes k (fun x => encode .nat (n x))) : Reads k n :=
  readNumeral (tail := fun _ => []) (by simpa only [encode,List.append_nil] using h)

theorem boolean {b : X → Bool} (h : Writes k (fun x => encode .bool (b x))) : Tests k (fun x => b x = true) :=
  (wordEq h (Writes.const [true])).congr fun x => by simp [encode]

private lemma listForm (f : A → Word) (l : List A) :
    encodeList f l = (l.flatMap fun x => true :: f x) ++ [false] := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [encodeList,ih,List.append_assoc]

/-- Write one result per element. The body receives both the element and
its index, with access to the original input. -/
theorem each {code : A → Word} (len : Sized code) {l : X → List A}
    (h : Writes k (fun x => encodeList code (l x))) (row : X → ℕ → A → Word)
    (body : ∀ {Y : Type} {w : Y → Word} (orig : Y → X) (j : Y → ℕ) (a : Y → A),
      Writes w (fun y => k (orig y)) → Reads w j → Writes w (fun y => code (a y)) →
      Writes w (fun y => row (orig y) (j y) (a y))) :
    Writes k (fun x => (List.ofFn fun j : Fin (l x).length => row x j.val (l x)[j.val]).flatten) := by
  have input : Writes k (fun x => encodeList code (l x) ++ []) := by simpa using h
  let n := fun x => (l x).length
  apply rows (a := fun z : Row n => row z.1 z.2.val (l z.1)[z.2.val]) (listLength len input)
  let idx := Reads.index n k
  have f := field len (xs := fun z : Row n => l z.1) input.lift idx
  exact body Sigma.fst (fun z => z.2.val) (fun z => (l z.1)[z.2.val])
    (Writes.input k).lift idx (wordPrefix f (len f))

theorem eachValue {code : A → Word} (len : Sized code) {l : X → List A}
    (h : Writes k (fun x => encodeList code (l x))) (row : X → A → Word)
    (body : ∀ {Y : Type} {w : Y → Word} (orig : Y → X) (a : Y → A),
      Writes w (fun y => k (orig y)) → Writes w (fun y => code (a y)) →
      Writes w (fun y => row (orig y) (a y))) :
    Writes k (fun x => (l x).flatMap (row x)) := by
  apply word_congr (each len h (fun x _ a => row x a) (fun orig _ a src _ val => body orig a src val))
  intro x; rw [List.ofFn_getElem_eq_map]; rfl

private theorem listMap {α β : Ty} {l : X → List α.denote} (h : Writes k (fun x => encode (.list α) (l x)))
    (f : X → α.denote → β.denote)
    (body : ∀ {Y : Type} {w : Y → Word} (orig : Y → X) (a : Y → α.denote),
      Writes w (fun y => k (orig y)) → Writes w (fun y => encode α (a y)) →
      Writes w (fun y => encode β (f (orig y) (a y)))) :
    Writes k (fun x => encode (.list β) ((l x).map (f x))) := by
  have rows := eachValue (sized α) h (fun x a => true :: encode β (f x a))
    (fun orig a src val => (Writes.const [true]).append (body orig a src val))
  apply word_congr (rows.append (Writes.const [false]))
  intro x; simp only [encode,listForm,List.flatMap_map,Function.comp_def]

private theorem bodyOnly {code : A → Word} {l : X → List A} (h : Writes k fun x => encodeList code (l x)) :
    Writes k (fun x => (l x).flatMap fun a => true :: code a) := by
  have w := word_congr h fun x => listForm code (l x)
  apply wordPrefix w
  exact num_congr (w.length.sub (Reads.const 1)) fun x => by simp

private theorem evalProgram {a b : Ty} (c : Code a b) :
    Writes (encode a) (fun x => encode b (c.eval x)) := by
  classical
  induction c with
  | id => exact Writes.input _
  | comp f g hf hg => exact words_comp (u := fun x => f.eval x) hg hf
  | fst => exact fst (Writes.input _)
  | snd => exact snd (Writes.input _)
  | pair f g hf hg => exact hf.append hg
  | const t v => exact Writes.const (encode t v)
  | branch test f g ht hf hg =>
    apply word_congr (conditionalW (boolean ht) hf hg); intro x; cases e : test.eval x <;> simp [Code.eval,e]
  | natAdd => exact ((natural (fst (Writes.input _))).add (natural (snd (Writes.input _)))).numeral
  | natSub => exact ((natural (fst (Writes.input _))).sub (natural (snd (Writes.input _)))).numeral
  | natMul => exact ((natural (fst (Writes.input _))).mul (natural (snd (Writes.input _)))).numeral
  | natLe =>
    have a := natural (fst (a := .nat) (b := .nat) (v := id) (Writes.input _))
    have b := natural (snd (a := .nat) (b := .nat) (v := id) (Writes.input _))
    obtain ⟨f,hf,e⟩ := a; obtain ⟨g,hg,t⟩ := b
    exact (show Tests _ (fun x : ℕ × ℕ => x.1 ≤ x.2) from
      ⟨_,FPPred.le hf hg,fun x => by rw [show f (encode (.pair .nat .nat) x) = x.1 from e x,show g (encode (.pair .nat .nat) x) = x.2 from t x]⟩).write
  | @listLen t =>
    apply Reads.numeral
    apply listLength (sized t) (tail := fun _ => [])
    simpa only [encode,List.append_nil] using Writes.input (encode (.list t))
  | listMap f ih =>
    apply listMap (Writes.input _) (fun _ a => f.eval a)
    exact fun orig a _ val => words_comp (u := a) ih val
  | boolNot =>
    exact word_congr ((wordEq (Writes.input (encode .bool)) (Writes.const [false])).write)
      fun x => by cases x <;> decide
  | boolAnd =>
    exact word_congr (((boolean (fst (a := .bool) (b := .bool) (v := id) (Writes.input _))).and
      (boolean (snd (v := id) (Writes.input _)))).write) fun ⟨p,q⟩ => by cases p <;> cases q <;> decide
  | boolOr =>
    exact word_congr (((boolean (fst (a := .bool) (b := .bool) (v := id) (Writes.input _))).or
      (boolean (snd (v := id) (Writes.input _)))).write) fun ⟨p,q⟩ => by cases p <;> cases q <;> decide
  | natEq => exact ((natural (fst (Writes.input _))).eq (natural (snd (Writes.input _)))).write
  | listSingle => exact (Writes.const [true]).append ((Writes.input _).append (Writes.const [false]))
  | @listAppend t =>
    have ha := bodyOnly (code := encode t) (l := Prod.fst) (fst (a := .list t) (b := .list t) (v := id) (Writes.input _))
    apply word_congr (ha.append (snd (v := id) (Writes.input _)))
    rintro ⟨s,t⟩; simp [Code.eval,encode,listForm,List.append_assoc]
  | @listJoin t =>
    let f := encode t
    have w := eachValue (sized (.list t)) (Writes.input (encode (.list (.list t))))
      (fun _ l => l.flatMap fun a => true :: f a) (fun orig a _ val => bodyOnly val)
    apply word_congr (w.append (Writes.const [false]))
    intro x; simp only [f,encode,Code.eval,listForm]
    congr 1
    induction x with
    | nil => rfl
    | cons a x ih => simp only [List.flatMap_cons,List.flatten_cons,List.flatMap_append,ih]
  | @listFilter t p hp =>
    have w := eachValue (sized t) (l := id) (Writes.input (encode (.list t)))
      (fun _ a => if p.eval a then true :: encode _ a else [])
      (fun orig a _ val => conditionalW (boolean (words_comp (u := a) hp val))
        ((Writes.const [true]).append val) (Writes.const []))
    apply word_congr (w.append (Writes.const [false]))
    intro l
    simp only [Code.eval,encode,listForm]
    congr 1
    induction l with
    | nil => rfl
    | cons a l ih => simp only [id_eq] at ih; cases h : p.eval a <;> simp [h,ih]
  | listMapEnv f ih =>
    apply listMap (snd (v := id) (Writes.input _)) (fun x a => f.eval (x.1,a))
    intro Y w orig a inp val
    exact words_comp (u := fun y => ((orig y).1,a y)) ih ((fst inp).append val)
  | @listEnum t =>
    let f := fun j (a : t.denote) => true :: (encode t a ++ numeral j)
    have w := each (sized t) (Writes.input (encode (.list t))) (fun _ => f)
      (fun orig j a _ idx val => (Writes.const [true]).append (val.append idx.numeral))
    apply word_congr (w.append (Writes.const [false]))
    intro l; simp only [Code.eval,encode,listForm]
    congr 1; apply congrArg List.flatten
    exact (map_zipIdx_eq_ofFn l (fun a j => f j a)).symm
  | listSum =>
    have w := eachValue (sized .nat) (Writes.input (encode (.list .nat)))
      (fun _ a => List.replicate a true) (fun orig a _ val => unaryW (natural val))
    apply word_congr (w.append (Writes.const [false]))
    intro l; change _ ++ [false] = List.replicate l.sum true ++ [false]; congr 1
    induction l with
    | nil => rfl
    | cons a l ih => simp only [List.flatMap_cons,List.sum_cons,ih,List.replicate_add]

theorem run {a b : Ty} (c : Code a b) {v : X → a.denote} (input : Writes k (fun x => encode a (v x))) :
    Writes k (fun x => encode b (c.eval (v x))) := words_comp (u := v) (evalProgram c) input

end Lax833301Proofs.PackingMachine
