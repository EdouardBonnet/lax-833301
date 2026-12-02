import Lax833301.Instances
import Lax323828Proofs.PCPFoundation.Classes.P.Pairing
import Lax323828Proofs.PCPFoundation.Classes.P.Unary
import Lax323828Proofs.RegisteredBridge.MultitapeTransducer
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.FinRange

/- Adapted from Édouard Bonnet’s lax-956329, revision b28034e, under the Apache License 2.0. -/

namespace Lax833301Proofs.WordTables

open Lax833301.Instances Lax434930.PolynomialTime
open Lax323828Proofs.PCPFoundation.Complexity

abbrev numeral := Lax429075.Encoding.encodeNat

variable {X : Type} {enc : X → Word}

def Writes (enc : X → Word) (w : X → Word) : Prop :=
  ∃ f ∈ FP, ∀ x, f (enc x) = w x

def Reads (enc : X → Word) (n : X → ℕ) : Prop :=
  ∃ f, UnaryFn f ∧ ∀ x, f (enc x) = n x

def Tests (enc : X → Word) (p : X → Prop) : Prop :=
  ∃ q, FPPred q ∧ ∀ x, q (enc x) ↔ p x

theorem Writes.machine {w : X → Word} (h : Writes enc w) : ∃ f, Poly f ∧ ∀ x, f (enc x) = w x := by
  obtain ⟨f,hf,e⟩ := h
  exact ⟨f,Lax323828Proofs.RegisteredBridge.FP_registered_computer hf,e⟩

theorem Writes.input (enc : X → Word) : Writes enc enc := by
  exact ⟨id,CobhamFP_subset_FP (Cobham.proj (0 : Fin 1)),fun _ => rfl⟩

theorem Writes.const (w : Word) : Writes enc (fun _ => w) :=
  ⟨_,constFn_mem_FP w,fun _ => rfl⟩

theorem Writes.append {a b : X → Word} (h : Writes enc a) (k : Writes enc b) :
    Writes enc (fun x => a x ++ b x) := by
  obtain ⟨f,hf,e⟩ := h
  obtain ⟨g,hg,t⟩ := k
  exact ⟨_,Cobham.appendFn_mem_FP hf hg,fun x => congrArg₂ (· ++ ·) (e x) (t x)⟩

theorem Writes.length {a : X → Word} (h : Writes enc a) : Reads enc (fun x => (a x).length) := by
  obtain ⟨f,hf,e⟩ := h
  exact ⟨_,UnaryFn.length hf,fun x => congrArg List.length (e x)⟩

theorem Reads.const (a : ℕ) : Reads enc (fun _ => a) := ⟨_,UnaryFn.const a,fun _ => rfl⟩

theorem Reads.add {a b : X → ℕ} (h : Reads enc a) (k : Reads enc b) :
    Reads enc (fun x => a x + b x) := by
  obtain ⟨f,hf,e⟩ := h
  obtain ⟨g,hg,t⟩ := k
  exact ⟨_,UnaryFn.add hf hg,fun x => by simp only [e,t]⟩

theorem Reads.sub {a b : X → ℕ} (h : Reads enc a) (k : Reads enc b) :
    Reads enc (fun x => a x - b x) := by
  obtain ⟨f,hf,e⟩ := h
  obtain ⟨g,hg,t⟩ := k
  exact ⟨_,UnaryFn.sub hf hg,fun x => by simp only [e,t]⟩

theorem Reads.mul {a b : X → ℕ} (h : Reads enc a) (k : Reads enc b) :
    Reads enc (fun x => a x * b x) := by
  obtain ⟨f,hf,e⟩ := h
  obtain ⟨g,hg,t⟩ := k
  exact ⟨_,UnaryFn.mul hf hg,fun x => by simp only [e,t]⟩

theorem Reads.div {a b : X → ℕ} (h : Reads enc a) (k : Reads enc b) :
    Reads enc (fun x => a x / b x) := by
  obtain ⟨f,hf,e⟩ := h
  obtain ⟨g,hg,t⟩ := k
  exact ⟨_,UnaryFn.div hf hg,fun x => by simp only [e,t]⟩

theorem Reads.mod {a b : X → ℕ} (h : Reads enc a) (k : Reads enc b) :
    Reads enc (fun x => a x % b x) := by
  obtain ⟨f,hf,e⟩ := h
  obtain ⟨g,hg,t⟩ := k
  exact ⟨_,UnaryFn.mod hf hg,fun x => by simp only [e,t]⟩

theorem Reads.min {a b : X → ℕ} (h : Reads enc a) (k : Reads enc b) :
    Reads enc (fun x => Min.min (a x) (b x)) := by
  obtain ⟨f,hf,e⟩ := h
  obtain ⟨g,hg,t⟩ := k
  exact ⟨_,UnaryFn.min hf hg,fun x => by simp only [e,t]⟩

theorem Reads.lt {a b : X → ℕ} (h : Reads enc a) (k : Reads enc b) :
    Tests enc (fun x => a x < b x) := by
  obtain ⟨f,hf,e⟩ := h
  obtain ⟨g,hg,t⟩ := k
  exact ⟨_,FPPred.lt hf hg,fun x => by simp only [e,t]⟩

theorem Reads.eq {a b : X → ℕ} (h : Reads enc a) (k : Reads enc b) :
    Tests enc (fun x => a x = b x) := by
  obtain ⟨f,hf,e⟩ := h
  obtain ⟨g,hg,t⟩ := k
  exact ⟨_,FPPred.eq hf hg,fun x => by simp only [e,t]⟩

theorem Tests.and {a b : X → Prop} (h : Tests enc a) (k : Tests enc b) : Tests enc (fun x => a x ∧ b x) := by
  obtain ⟨f,hf,e⟩ := h
  obtain ⟨g,hg,t⟩ := k
  exact ⟨_,hf.and hg,fun x => and_congr (e x) (t x)⟩

theorem Tests.or {a b : X → Prop} (h : Tests enc a) (k : Tests enc b) : Tests enc (fun x => a x ∨ b x) := by
  obtain ⟨f,hf,e⟩ := h
  obtain ⟨g,hg,t⟩ := k
  exact ⟨_,hf.or hg,fun x => or_congr (e x) (t x)⟩

theorem Tests.congr {p q : X → Prop} (h : Tests enc p) (e : ∀ x, p x ↔ q x) : Tests enc q := by
  obtain ⟨a,ha,t⟩ := h
  exact ⟨a,ha,fun x => (t x).trans (e x)⟩

theorem Tests.choose {p : X → Prop} [DecidablePred p] {a b : X → ℕ} (h : Tests enc p)
    (k : Reads enc a) (l : Reads enc b) : Reads enc (fun x => if p x then a x else b x) := by
  classical
  obtain ⟨q,hq,e⟩ := h
  obtain ⟨f,hf,t⟩ := k
  obtain ⟨g,hg,u⟩ := l
  exact ⟨_,UnaryFn.ite hq hf hg,fun x => by simp only [e,t,u]⟩

theorem Tests.branch {p a b : X → Prop} [DecidablePred p] (h : Tests enc p) (k : Tests enc a) (l : Tests enc b) :
    Tests enc (fun x => if p x then a x else b x) := by
  obtain ⟨q,hq,e⟩ := h
  obtain ⟨f,hf,t⟩ := k
  obtain ⟨g,hg,u⟩ := l
  refine ⟨_,(hq.and hf).or (hq.not.and hg),fun x => ?_⟩
  simp only [e,t,u]
  split_ifs <;> simp_all

theorem Tests.write {p : X → Prop} [DecidablePred p] (h : Tests enc p) :
    Writes enc (fun x => [decide (p x)]) := by
  classical
  obtain ⟨q,hq,e⟩ := h
  exact ⟨_,hq.flag_mem_FP,fun x => by simp only [e]⟩

theorem Reads.numeral {a : X → ℕ} (h : Reads enc a) : Writes enc (fun x => numeral (a x)) := by
  obtain ⟨f,hf,e⟩ := h
  exact (Writes.append (a := fun x => List.replicate (a x) true)
    ⟨_,hf.mem_FP,fun x => by simp only [e]⟩ (Writes.const [false]))

theorem Writes.drop {a : X → Word} {n : X → ℕ} (h : Writes enc a) (k : Reads enc n) :
    Writes enc (fun x => (a x).drop (n x)) := by
  obtain ⟨f,hf,e⟩ := h
  obtain ⟨g,hg,t⟩ := k
  exact ⟨_,dropLenFn_mem_FP hg.mem_FP hf,fun x => by simp only [List.length_replicate,e,t]⟩

private theorem read_bit {a : Word → Word} {n : Word → ℕ} (h : a ∈ FP) (k : UnaryFn n) :
    FPPred (fun z => bitOf (a z) (n z) = true) := by
  apply FPPred.of_flag
  have hread := binFn_mem_FP (g := bitAt) Cobham.bitAtFn k.mem_FP h
  simpa only [bitAt_eq,List.length_replicate] using hread

theorem Writes.bit {a : X → Word} {n : X → ℕ} (h : Writes enc a) (k : Reads enc n) :
    Tests enc (fun x => bitOf (a x) (n x) = true) := by
  obtain ⟨f,hf,e⟩ := h
  obtain ⟨g,hg,t⟩ := k
  exact ⟨_,read_bit hf hg,fun x => by simp only [e,t]⟩

/-- Read a unary field from the front of a computed suffix. -/
theorem readNumeral {n : X → ℕ} {tail : X → Word}
    (h : Writes enc (fun x => numeral (n x) ++ tail x)) : Reads enc n := by
  obtain ⟨f,hf,corr⟩ := h
  let p := fun w : Word => ¬ bitOf (f (pairFst w)) (pairSnd w).length = true
  have hp : FPPred p := (read_bit (mem_FP_comp pairFst_mem_FP hf) UnaryFn.index).not
  refine ⟨_,(UnaryFn.length hf).find hp,fun x => ?_⟩
  have len : n x < (f (enc x)).length := by simp [corr,numeral,Lax429075.Encoding.encodeNat]
  apply (List.findIdx_eq (by simpa only [List.length_range] using len)).mpr
  simp only [List.getElem_range,p,pairFst_pair,pairSnd_pair,List.length_replicate,corr]
  have test (i : ℕ) (hi : i ≤ n x) :
      bitOf (numeral (n x) ++ tail x) i = decide (i < n x) := by
    rw [bitOf_append_left (by simp [numeral,Lax429075.Encoding.encodeNat]; omega)]
    unfold numeral Lax429075.Encoding.encodeNat
    by_cases lt : i < n x
    · rw [bitOf_append_left (by simpa using lt),bitOf_eq_getElem (by simpa using lt)]
      simp [lt]
    · have ei : i = n x := by omega
      subst i
      rw [bitOf_append_right (by simp)]
      simp [bitOf]
  constructor
  · simp [test _ le_rfl]
  · intro j hj
    simp [test _ hj.le,hj]

abbrev Row {X : Type} (n : X → ℕ) := (x : X) × Fin (n x)

def withIndex {n : X → ℕ} (enc : X → Word) (z : Row n) : Word :=
  pair (enc z.1) (List.replicate z.2.val true)

theorem Writes.lift {n : X → ℕ} {a : X → Word} (h : Writes enc a) :
    Writes (withIndex (n := n) enc) (fun z => a z.1) := by
  obtain ⟨f,hf,e⟩ := h
  exact ⟨_,mem_FP_comp pairFst_mem_FP hf,fun z => by simpa [withIndex,Function.comp_def] using e z.1⟩

theorem Reads.lift {n : X → ℕ} {a : X → ℕ} (h : Reads enc a) :
    Reads (withIndex (n := n) enc) (fun z => a z.1) := by
  obtain ⟨f,hf,e⟩ := h
  exact ⟨_,hf.comp pairFst_mem_FP,fun z => by simpa [withIndex] using e z.1⟩

theorem Reads.index (n : X → ℕ) (enc : X → Word) :
    Reads (withIndex (n := n) enc) (fun z => z.2.val) :=
  ⟨_,UnaryFn.index,fun z => by simp [withIndex]⟩

theorem rows {n : X → ℕ} {a : Row n → Word} (hn : Reads enc n) (h : Writes (withIndex enc) a) :
    Writes enc (fun x => (List.ofFn fun i => a ⟨x,i⟩).flatten) := by
  obtain ⟨m,hm,count⟩ := hn
  obtain ⟨f,hf,e⟩ := h
  refine ⟨_,flatMap_range_mem_FP hf hm.mem_FP,fun x => ?_⟩
  simp only [List.length_replicate,count]
  apply congrArg List.flatten
  apply List.ext_getElem (by simp)
  intro i hi hi'
  simpa [withIndex] using e ⟨x,⟨i,by simpa using hi⟩⟩

end Lax833301Proofs.WordTables
