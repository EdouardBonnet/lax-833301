import Lax833301Proofs.WordTables

/- Adapted from Édouard Bonnet’s lax-956329, revision b28034e, under the Apache License 2.0. -/

namespace Lax833301Proofs.TableScan

open Lax833301.Instances Lax434930.PolynomialTime Lax323828Proofs.PCPFoundation.Complexity WordTables

variable {X Y : Type} {enc : X → Word} {key : Y → Word}

theorem words_comp {u : Y → X} {a : X → Word} (h : Writes enc a) (k : Writes key (fun y => enc (u y))) :
    Writes key (fun y => a (u y)) := by
  obtain ⟨f,hf,e⟩ := h
  obtain ⟨g,hg,t⟩ := k
  exact ⟨_,mem_FP_comp hg hf,fun y => by simp only [Function.comp_def,t,e]⟩

theorem num_comp {u : Y → X} {a : X → ℕ} (h : Reads enc a) (k : Writes key (fun y => enc (u y))) :
    Reads key (fun y => a (u y)) := by
  obtain ⟨f,hf,e⟩ := h
  obtain ⟨g,hg,t⟩ := k
  exact ⟨_,hf.comp hg,fun y => by simp only [t,e]⟩

theorem num_congr {a b : X → ℕ} (ha : Reads enc a) (e : ∀ x, a x = b x) : Reads enc b := by
  obtain ⟨f,hf,t⟩ := ha
  exact ⟨f,hf,fun x => (t x).trans (e x)⟩

theorem word_congr {a b : X → Word} (ha : Writes enc a) (e : ∀ x, a x = b x) : Writes enc b := by
  obtain ⟨f,hf,t⟩ := ha
  exact ⟨f,hf,fun x => (t x).trans (e x)⟩

def register (z : Word) (i : ℕ) := pair z (List.replicate i true)

theorem source {w : X → Word} {i : X → ℕ} :
    Writes (fun x => register (w x) (i x)) w := ⟨_,pairFst_mem_FP,fun _ => by simp [register]⟩

theorem cursor {w : X → Word} {i : X → ℕ} :
    Reads (fun x => register (w x) (i x)) i := ⟨_,UnaryFn.index,fun _ => by simp [register]⟩

/-- Iterate a numeric state up to a known polynomial bound. For valid inputs only
reachable states need a specification. Truncation gives a total machine on all words. -/
theorem scan {n cap : X → ℕ} {state : X → ℕ → ℕ}
    (hn : Reads enc n) (hc : Reads enc cap) (h₀ : Reads enc fun x => state x 0)
    (bounded : ∀ x j, j ≤ n x → state x j ≤ cap x)
    (step : Reads (fun z : Row n => register (enc z.1) (state z.1 z.2.val))
      (fun z => state z.1 (z.2.val+1))) : Reads enc (fun x => state x (n x)) := by
  obtain ⟨k,hk,ek⟩ := hn
  obtain ⟨c,hc,ec⟩ := hc
  obtain ⟨a,ha,ea⟩ := h₀
  obtain ⟨f,hf,ef⟩ := step
  let next (w : Word) (s : ℕ) := min (f (register w s)) (c w)
  let init (w : Word) := min (a w) (c w)
  have prog : UnaryFn (fun w => next (pairFst w) (pairSnd w).length) :=
    (hf.comp (mem_FP_pair pairFst_mem_FP UnaryFn.index.mem_FP)).min hc.lift
  have it := UnaryFn.iterate prog (ha.min hc) hk hc (by
    intro w j _
    cases j with
    | zero => exact Nat.min_le_right _ _
    | succ j => rw [Function.iterate_succ_apply']; exact Nat.min_le_right _ _)
  refine ⟨_,it,fun x => ?_⟩
  rw [ek]
  suffices all : ∀ j ≤ n x, (next (enc x))^[j] (init (enc x)) = state x j from all _ le_rfl
  intro j hj
  induction j with
  | zero => simp only [Function.iterate_zero_apply,init,ea,ec,Nat.min_eq_left (bounded x 0 hj)]
  | succ j ih =>
    rw [Function.iterate_succ_apply',ih (by omega)]
    change min (f (register _ _)) _ = _
    rw [show f (register (enc x) (state x j)) = state x (j+1) from ef ⟨x,⟨j,hj⟩⟩,ec,
      Nat.min_eq_left (bounded x (j+1) hj)]

theorem bits {a b : X → Word} (h : Writes enc (fun x => a x ++ b x))
    (size : Reads enc (fun x => (a x).length)) : Writes enc b :=
  word_congr (h.drop size) (fun _ => List.drop_left)

theorem numeralTail {n : X → ℕ} {b : X → Word} (h : Writes enc (fun x => numeral (n x) ++ b x)) :
    Writes enc b := bits h (by simpa [numeral,Lax429075.Encoding.encodeNat] using (readNumeral h).add (Reads.const 1))

def before (entries : List Word) (j : ℕ) : ℕ := (entries.take j).flatten.length

private theorem bound {entries : List Word} {j : ℕ} (tail : Word) :
    before entries j ≤ (entries.flatten ++ tail).length := by
  have e := congrArg (fun a : List Word => a.flatten.length) (List.take_append_drop j entries)
  simp only [List.flatten_append,List.length_append] at e
  simp only [before,List.length_append]
  omega

private theorem drop_before (entries : List Word) (tail : Word) (j : ℕ) :
    (entries.flatten ++ tail).drop (before entries j) = (entries.drop j).flatten ++ tail := by
  have eq : entries.flatten ++ tail =
      (entries.take j).flatten ++ ((entries.drop j).flatten ++ tail) := by
    rw [← List.append_assoc,← List.flatten_append,List.take_append_drop]
  rw [eq]
  exact List.drop_left

private theorem advance {entries : List Word} {j : ℕ} (lt : j < entries.length) :
    before entries (j+1) = before entries j + entries[j].length := by
  simp only [before,List.take_succ_eq_append_getElem lt,List.flatten_append,List.flatten_singleton,List.length_append]

private theorem suffix {entries : List Word} {j : ℕ} (lt : j < entries.length) (tail : Word) :
    (entries.drop j).flatten ++ tail = entries[j] ++ ((entries.drop (j+1)).flatten ++ tail) := by
  conv_lhs => rw [List.drop_eq_getElem_cons lt,List.flatten_cons,List.append_assoc]

/-- Locate a record in an array of variable-length fields. Its size reader may
use both the original input and the unconsumed suffix. -/
theorem array_offset {entries : X → List Word} {tail : X → Word} {index : X → ℕ}
    (input : Writes enc fun x => (entries x).flatten ++ tail x)
    (idx : Reads enc index) (valid : ∀ x, index x ≤ (entries x).length)
    (field : ∀ {Y : Type} {key : Y → Word} (u : Y → X) (i : (y : Y) → Fin (entries (u y)).length)
      (w : Y → Word), Writes key (fun y => enc (u y)) →
        Writes key (fun y => (entries (u y))[i y] ++ w y) → Reads key (fun y => (entries (u y))[i y].length)) :
    Reads enc (fun x => before (entries x) (index x)) := by
  apply scan (state := fun x j => before (entries x) j) idx input.length (Reads.const 0) (fun x _ _ => bound (tail x))
  let key := fun z : Row index => register (enc z.1) (before (entries z.1) z.2.val)
  let i (z : Row index) : Fin (entries z.1).length := ⟨z.2.val,z.2.isLt.trans_le (valid z.1)⟩
  let rest := fun z : Row index => ((entries z.1).drop (z.2.val+1)).flatten ++ tail z.1
  have src : Writes key (fun z => enc z.1) := source
  have pos : Reads key (fun z => before (entries z.1) z.2.val) := cursor
  have rem := (words_comp input src).drop pos
  have hw : Writes key (fun z => (entries z.1)[i z] ++ rest z) :=
    word_congr rem (fun z => (drop_before ..).trans (suffix (i z).isLt _))
  exact num_congr (pos.add (field _ i rest src hw)) (fun z => (advance (i z).isLt).symm)

theorem array_suffix {entries : X → List Word} {tail : X → Word} {index : X → ℕ}
    (input : Writes enc fun x => (entries x).flatten ++ tail x)
    (off : Reads enc fun x => before (entries x) (index x)) :
    Writes enc fun x => ((entries x).drop (index x)).flatten ++ tail x :=
  word_congr (input.drop off) fun _ => drop_before ..

/-- A bounded search whose first successful index has a specified value. -/
theorem findIndex {n val : X → ℕ} {p : Row n → Prop} (hn : Reads enc n)
    (hp : Tests (withIndex enc) p) (lt : ∀ x, val x < n x)
    (hit : ∀ x, p ⟨x,⟨val x,lt x⟩⟩) (miss : ∀ x (i : Fin (n x)), i.val < val x → ¬ p ⟨x,i⟩) :
    Reads enc val := by
  classical
  obtain ⟨m,hm,em⟩ := hn
  obtain ⟨q,hq,eq⟩ := hp
  refine ⟨_,hm.find hq,fun x => ?_⟩
  rw [em]
  apply (List.findIdx_eq (by simpa only [List.length_range] using lt x)).mpr
  simp only [List.getElem_range,decide_eq_true_eq,decide_eq_false_iff_not]
  constructor
  · exact (eq ⟨x,⟨_,lt x⟩⟩).mpr (hit x)
  · intro j hj
    exact fun h => miss x ⟨j,hj.trans (lt x)⟩ hj ((eq ⟨x,⟨j,hj.trans (lt x)⟩⟩).mp h)

theorem count {n : X → ℕ} {p : Row n → Prop} [DecidablePred p] (hn : Reads enc n)
    (hp : Tests (withIndex enc) p) :
    Reads enc (fun x => (Finset.univ.filter (fun i : Fin (n x) => p ⟨x,i⟩)).card) := by
  classical
  obtain ⟨m,hm,em⟩ := hn
  obtain ⟨q,hq,eq⟩ := hp
  refine ⟨_,hm.count hq,fun x => ?_⟩
  dsimp only
  rw [em,Finset.card_filter,Finset.card_filter,← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro j _
  simp only [← eq ⟨x,j⟩,withIndex]

theorem chooseOn {p : X → Prop} [DecidablePred p] {a : X → ℕ} (h : Tests enc p)
    (yes : Reads (fun z : {x // p x} => enc z.val) (fun z => a z.val))
    (no : Reads (fun z : {x // ¬p x} => enc z.val) (fun z => a z.val)) : Reads enc a := by
  classical
  obtain ⟨q,hq,e⟩ := h
  obtain ⟨f,hf,t⟩ := yes
  obtain ⟨g,hg,u⟩ := no
  refine ⟨_,UnaryFn.ite hq hf hg,fun x => ?_⟩
  by_cases hx : p x
  · simpa only [if_pos ((e x).mpr hx)] using t ⟨x,hx⟩
  · simpa only [if_neg (mt (e x).mp hx)] using u ⟨x,hx⟩

theorem restrictNum {u : Y → X} {a : X → ℕ} (h : Reads enc a) :
    Reads (fun y => enc (u y)) (fun y => a (u y)) := by
  obtain ⟨f,hf,e⟩ := h
  exact ⟨f,hf,fun y => e (u y)⟩

theorem restrictWord {u : Y → X} {a : X → Word} (h : Writes enc a) :
    Writes (fun y => enc (u y)) (fun y => a (u y)) := by
  obtain ⟨f,hf,e⟩ := h
  exact ⟨f,hf,fun y => e (u y)⟩

end Lax833301Proofs.TableScan
