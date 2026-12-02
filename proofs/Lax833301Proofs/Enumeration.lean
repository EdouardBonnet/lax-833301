import Lax833301Proofs.TableScan
import Mathlib.Data.List.Nodup

namespace Lax833301Proofs.Enumeration

open Lax434930.PolynomialTime Lax323828Proofs.PCPFoundation.Complexity WordTables TableScan

variable {B X : Type} {base : B → Word} {key : X → Word}

theorem pairW {a b : X → Word} (ha : Writes key a) (hb : Writes key b) :
    Writes key (fun x => pair (a x) (b x)) := by
  obtain ⟨f,hf,e⟩ := ha
  obtain ⟨g,hg,t⟩ := hb
  exact ⟨_,mem_FP_pair hf hg,fun x => by simp only [e,t]⟩

theorem fstW {a b : X → Word} (h : Writes key fun x => pair (a x) (b x)) : Writes key a := by
  obtain ⟨f,hf,e⟩ := h
  exact ⟨_,mem_FP_comp hf pairFst_mem_FP,fun x => by simp only [Function.comp_apply,e,pairFst_pair]⟩

theorem sndW {a b : X → Word} (h : Writes key fun x => pair (a x) (b x)) : Writes key b := by
  obtain ⟨f,hf,e⟩ := h
  exact ⟨_,mem_FP_comp hf pairSnd_mem_FP,fun x => by simp only [Function.comp_apply,e,pairSnd_pair]⟩

theorem pair_inj {a b c d : Word} (h : pair a b = pair c d) : a = c ∧ b = d :=
  ⟨by simpa only [pairFst_pair] using congrArg pairFst h,by simpa only [pairSnd_pair] using congrArg pairSnd h⟩

theorem unaryW {n : X → ℕ} (hn : Reads key n) : Writes key (fun x => List.replicate (n x) true) := by
  obtain ⟨f,hf,e⟩ := hn
  exact ⟨_,hf.mem_FP,fun x => by simp only [e]⟩

theorem wordEq {a b : X → Word} (ha : Writes key a) (hb : Writes key b) : Tests key fun x => a x = b x := by
  classical
  obtain ⟨f,hf,e⟩ := ha
  obtain ⟨g,hg,t⟩ := hb
  refine ⟨fun w => decide (f w = g w) = true,FPPred.of_flag ?_,fun x => by simp only [decide_eq_true_eq,e,t]⟩
  have h := binFn_mem_FP (g := Cobham.eqFlag) (Cobham.eqFlag_mem (Cobham.proj 0) (Cobham.proj 1)) hf hg
  apply mem_FP_of_eq h
  intro w
  rcases Cobham.eqFlag_flag (f w) (g w) with h | h
  · simp [h,(Cobham.eqFlag_eq_true_iff ..).mp h]
  · have ne : f w ≠ g w := fun eq => by simpa [h] using (Cobham.eqFlag_eq_true_iff ..).mpr eq
    simp [h,ne]

theorem conditionalW {p : X → Prop} [DecidablePred p] {a b : X → Word}
    (hp : Tests key p) (ha : Writes key a) (hb : Writes key b) :
    Writes key (fun x => if p x then a x else b x) := by
  classical
  obtain ⟨q,hq,e⟩ := hp
  obtain ⟨f,hf,t⟩ := ha
  obtain ⟨g,hg,u⟩ := hb
  exact ⟨_,hq.ite_mem_FP hf hg,fun x => by simp only [e,t,u]⟩

/-- The enumeration order also numbers the vertices of the output matrix. -/
structure Family {B : Type} (base : B → Word) (A : B → Type) where
  code : (b : B) → A b → Word
  injective : ∀ b, Function.Injective (code b)
  elems : (b : B) → List (A b)
  nodup : ∀ b, (elems b).Nodup
  complete : ∀ b a, a ∈ elems b
  emit : ∀ {X : Type} {key : X → Word} (u : X → B)
    (row : (x : X) → A (u x) → Word), Writes key (fun x => base (u x)) →
    Writes (fun z : (x : X) × A (u x) => pair (key z.1) (code _ z.2)) (fun z => row z.1 z.2) →
    Writes key (fun x => (elems (u x)).flatMap (row x))

variable {A C : B → Type}

def finite (n : B → ℕ) (h : Reads base n) : Family base (fun b => Fin (n b)) where
  code _ i := List.replicate i.val true
  injective _ _ _ e := Fin.ext (by simpa using congrArg List.length e)
  elems b := List.ofFn (id : Fin (n b) → _)
  nodup _ := List.nodup_ofFn.mpr Function.injective_id
  complete _ i := List.mem_ofFn.mpr ⟨i,rfl⟩
  emit u row src body := word_congr (rows (num_comp h src) body) (fun x => by
    simp only [List.flatMap, List.map_ofFn,Function.comp_def,id_eq])

def tag {α β : Type} (a : α → Word) (b : β → Word) : α ⊕ β → Word
  | .inl x => pair [false] (a x)
  | .inr y => pair [true] (b y)

def sum (D : Family base A) (E : Family base C) : Family base (fun b => A b ⊕ C b) where
  code b := tag (D.code b) (E.code b)
  injective _ := by
    rintro (a|a) (b|b) h <;> obtain ⟨e,t⟩ := pair_inj h <;> try contradiction
    · exact congrArg Sum.inl (D.injective _ t)
    · exact congrArg Sum.inr (E.injective _ t)
  elems b := (D.elems b).map Sum.inl ++ (E.elems b).map Sum.inr
  nodup b := List.nodup_append.mpr ⟨(D.nodup b).map Sum.inl_injective,(E.nodup b).map Sum.inr_injective,by simp [List.disjoint_left]⟩
  complete b := by rintro (a|c) <;> simp [D.complete,E.complete]
  emit := by
    intro X key u row src body
    have left := D.emit u (fun x a => row x (.inl a)) src
    have right := E.emit u (fun x a => row x (.inr a)) src
    apply word_congr ((left ?_).append (right ?_)) (fun _ => by simp only [List.flatMap_append,List.flatMap_map,Function.comp_def])
    · apply words_comp (u := fun z : (x : X) × A (u x) => ⟨z.1,.inl z.2⟩) body
      exact pairW (fstW (Writes.input _)) (pairW (Writes.const _) (sndW (Writes.input _)))
    · apply words_comp (u := fun z : (x : X) × C (u x) => ⟨z.1,.inr z.2⟩) body
      exact pairW (fstW (Writes.input _)) (pairW (Writes.const _) (sndW (Writes.input _)))

def extend (D : Family base A) (z : Sigma A) := pair (base z.1) (D.code _ z.2)

def sigma (D : Family base A) {F : Sigma A → Type} (E : Family (extend D) F) :
    Family base (fun b => (a : A b) × F ⟨b,a⟩) where
  code b z := pair (D.code b z.1) (E.code _ z.2)
  injective b := by
    rintro ⟨a,v⟩ ⟨c,w⟩ h
    obtain ⟨left,right⟩ := pair_inj h
    have ac : a = c := D.injective b left
    subst c; exact congrArg (Sigma.mk a) (E.injective _ right)
  elems b := (D.elems b).sigma fun a => E.elems ⟨b,a⟩
  nodup b := (D.nodup b).sigma fun a => E.nodup ⟨b,a⟩
  complete b := by rintro ⟨a,v⟩; simp [List.sigma,D.complete,E.complete]
  emit := by
    intro X key u row src body
    let k := fun z : (x : X) × A (u x) => pair (key z.1) (D.code _ z.2)
    let v := fun z : (x : X) × A (u x) => (⟨u z.1,z.2⟩ : Sigma A)
    apply word_congr (D.emit u (fun x a => (E.elems ⟨u x,a⟩).flatMap fun c => row x ⟨a,c⟩) src ?_)
      (fun _ => by simp only [List.sigma,List.flatMap_assoc,List.flatMap_map,Function.comp_def])
    apply E.emit (key := k) v (fun z c => row z.1 ⟨z.2,c⟩)
    · exact pairW (words_comp (u := Sigma.fst) src (fstW (Writes.input _))) (sndW (Writes.input _))
    · apply words_comp (u := fun z : (z : (x : X) × A (u x)) × F (v z) => ⟨z.1.1,⟨z.1.2,z.2⟩⟩) body
      have input := Writes.input (fun z : (z : (x : X) × A (u x)) × F (v z) => pair (k z.1) (E.code _ z.2))
      exact pairW (fstW (fstW input)) (pairW (sndW (fstW input)) (sndW input))

def rebase {Y : Type} {enc : Y → Word} (D : Family base A)
    (u : Y → B) (src : Writes enc (fun y => base (u y))) : Family enc (fun y => A (u y)) where
  code y := D.code (u y)
  injective y := D.injective (u y)
  elems y := D.elems (u y)
  nodup y := D.nodup (u y)
  complete y := D.complete (u y)
  emit v row h body := D.emit (fun x => u (v x)) row (words_comp (u := v) src h) body

def transport (D : Family base A) (e : ∀ b, A b ≃ C b) : Family base C where
  code b c := D.code b ((e b).symm c)
  injective b := (D.injective b).comp (e b).symm.injective
  elems b := (D.elems b).map (e b)
  nodup b := (D.nodup b).map (e b).injective
  complete b c := List.mem_map.mpr ⟨(e b).symm c,D.complete ..,(e b).apply_symm_apply _⟩
  emit {X} _ u row src body := by
    apply word_congr (D.emit u (fun x a => row x (e _ a)) src ?_) (fun _ => by simp [List.flatMap_map,Function.comp_def])
    apply words_comp (u := fun z : (x : X) × A (u x) => ⟨z.1,e _ z.2⟩) body
    simpa only [Equiv.symm_apply_apply] using Writes.input _

def prod (D : Family base A) (E : Family base C) : Family base (fun b => A b × C b) :=
  transport (sigma D (rebase E Sigma.fst (fstW (Writes.input _)))) (fun b => Equiv.sigmaEquivProd (A b) (C b))

noncomputable def constFamily (base : B → Word) (α : Type) [Fintype α] : Family base (fun _ => α) :=
  transport (finite _ (Reads.const (Fintype.card α))) (fun _ => (Fintype.equivFin α).symm)

noncomputable def numbering (D : Family base A) (b : B) : Fin (D.elems b).length ≃ A b :=
  Equiv.ofBijective (D.elems b).get ⟨fun _ _ => (D.nodup b).get_inj_iff.mp,fun a => List.mem_iff_get.mp (D.complete b a)⟩

end Lax833301Proofs.Enumeration
