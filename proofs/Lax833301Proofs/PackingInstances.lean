import Lax833301Proofs.PackingReductions.Numbers.Partition3.FromPartition4.Adequacy
import Lax833301.ThreePartition
import Mathlib.Tactic

namespace Lax833301Proofs.PackingInstances

open PackingReductions Lax833301.ThreePartition

private theorem numbered {α : Type} [Fintype α] (a : α → ℕ) (b m : ℕ) (n : Fintype.card α = 3*m) :
    (∃ parts, IsSizedPartition a 3 b parts) ↔
    ∃ f : α → Fin m, ∀ j, (Finset.univ.filter fun i => f i=j).card=3 ∧
      (∑ i ∈ Finset.univ.filter (fun i => f i=j), a i)=b := by
  classical
  constructor
  · rintro ⟨parts,h⟩
    have card : Fintype.card (↥parts) = m := by
      simp only [Fintype.card_coe]; have c := h.card_univ; omega
    let e := Fintype.equivFinOfCardEq card
    choose part mem inside using h.exists_mem
    let f (v : α) := e ⟨part v,mem v⟩
    refine ⟨f,fun j => ?_⟩
    have field : (Finset.univ.filter fun i => f i = j) = (e.symm j).val := by
      ext i; simp only [Finset.mem_filter,Finset.mem_univ,true_and]
      constructor
      · intro eq
        have hpart : (⟨part i,mem i⟩ : ↥parts) = e.symm j := e.injective (eq.trans (e.apply_symm_apply j).symm)
        exact (congrArg Subtype.val hpart) ▸ inside i
      · intro belongs
        have hpart := h.eq_of_mem (mem i) (e.symm j).property (inside i) belongs
        exact (congrArg e (Subtype.ext hpart)).trans (e.apply_symm_apply j)
    rw [field]; exact h.2 _ (e.symm j).property
  · rintro ⟨f,h⟩
    let group (j : Fin m) := Finset.univ.filter fun i => f i=j
    refine ⟨Finset.univ.image group,?_,?_⟩
    · intro i
      refine ⟨group (f i),⟨Finset.mem_image_of_mem _ (Finset.mem_univ _),by simp [group]⟩,?_⟩
      rintro p ⟨hp,hi⟩; obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hp
      have eq : f i=j := (Finset.mem_filter.mp hi).2
      rw [eq]
    · intro p hp; obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hp; exact h j

private def m (T : NumberTargetInstance) := T.nums.length/3

private lemma sameLength (T : NumberTargetInstance) (divides : 3 ∣ T.nums.length) :
    3*m T = T.nums.length := Nat.mul_div_cancel' divides

private def labels (T : NumberTargetInstance) (divides : 3 ∣ T.nums.length) :=
  finCongr (sameLength T divides)

private def values (T : NumberTargetInstance) (divides : 3 ∣ T.nums.length) (i : Fin (3*m T)) :=
  T.nums.get (labels T divides i)

private lemma values_list (T : NumberTargetInstance) (divides : 3 ∣ T.nums.length) :
    List.ofFn (values T divides) = T.nums := by
  apply List.ext_getElem (by simp [sameLength T divides])
  intro i h g; rw [List.getElem_ofFn]; rfl

def make (T : NumberTargetInstance) (w : ThreePartitionWindow T) (nonempty : T.nums.length ≠ 0)
    (divides : 3 ∣ T.nums.length) : Instance where
  m := m T
  b := T.target
  nonempty := by have := sameLength T divides; omega
  size := values T divides
  small i := (w.1 _ (List.get_mem T.nums (labels T divides i))).2
  large i := (w.1 _ (List.get_mem T.nums (labels T divides i))).1
  total := by
    have h := w.2; rw [←sameLength T divides,Nat.mul_assoc] at h
    rw [←List.sum_ofFn,values_list]; omega

lemma good_iff (T : NumberTargetInstance) (w : ThreePartitionWindow T) (nz : T.nums.length ≠ 0)
    (dvd : 3 ∣ T.nums.length) : (make T w nz dvd).Positive ↔ THREE_PARTITION T := by
  classical
  refine (numbered (values T dvd) T.target (m T) (Fintype.card_fin _)).symm.trans ?_
  let e := labels T dvd
  constructor
  · rintro ⟨parts,h⟩
    refine ⟨parts.image (fun p => p.map e.toEmbedding),?_⟩
    simpa only [values,←show labels T dvd = e from rfl,Equiv.apply_symm_apply,List.get_eq_getElem] using h.map e
  · rintro ⟨parts,h⟩; exact ⟨_,h.map e.symm⟩

private theorem empty_yes (T : NumberTargetInstance) (h : T.nums.length=0) : THREE_PARTITION T := by
  classical
  refine ⟨∅,fun i => ?_,by simp⟩
  have := i.isLt; omega

private theorem indivisible_no (T : NumberTargetInstance) (h : ¬ 3 ∣ T.nums.length) : ¬ THREE_PARTITION T := by
  rintro ⟨parts,p⟩
  have eq := p.card_univ; simp only [Fintype.card_fin] at eq
  exact h ⟨parts.card,eq.trans (Nat.mul_comm _ _)⟩

def yes : Instance where
  m := 1
  b := 3
  nonempty := by decide
  size _ := 1
  small _ := by decide
  large _ := by decide
  total := by simp

private theorem yes_positive : yes.Positive := by
  refine ⟨fun _ => (0 : Fin 1),fun j => ?_⟩
  fin_cases j; simp [yes]; exact Finset.card_fin 3

private def parity : NumberTargetInstance := ⟨[4,4,4,6,6,6],15⟩
def no : Instance := make parity (by decide) (by decide) (by decide)
private theorem no_negative : ¬ no.Positive :=
  fun h => not_threePartition_parityNo ((good_iff parity _ _ _).mp h)

def normalize (T : NumberTargetInstance) (w : ThreePartitionWindow T) : Instance :=
  if h : T.nums.length=0 then yes else
    if v : 3 ∣ T.nums.length then make T w h v else no

theorem normalize_correct (T : NumberTargetInstance) (w : ThreePartitionWindow T) :
    (normalize T w).Positive ↔ THREE_PARTITION T := by
  unfold normalize
  split_ifs with nz dvd
  · exact iff_of_true yes_positive (empty_yes T nz)
  · exact good_iff T w nz dvd
  · exact iff_of_false no_negative (indivisible_no T dvd)

theorem normalize_bits (T : NumberTargetInstance) (w : ThreePartitionWindow T) :
    (normalize T w).bits = if T.nums.length=0 then yes.bits else if T.nums.length%3=0 then
      Lax429075.Encoding.encodeNat (T.nums.length/3) ++ Lax429075.Encoding.encodeNat T.target ++
        (T.nums.map Lax429075.Encoding.encodeNat).flatten else no.bits := by
  unfold normalize
  by_cases h : T.nums.length=0
  · simp [h]
  by_cases v : 3 ∣ T.nums.length
  · rw [dif_neg h,dif_pos v,if_neg h,if_pos (Nat.dvd_iff_mod_eq_zero.mp v)]
    unfold Instance.bits
    have fields := congrArg (List.map Lax429075.Encoding.encodeNat) (values_list T v)
    rw [List.map_ofFn] at fields
    change _ ++ _ ++ (List.ofFn (Lax429075.Encoding.encodeNat ∘ values T v)).flatten = _
    rw [fields]; rfl
  · simp [h,v,show T.nums.length%3≠0 from mt Nat.dvd_iff_mod_eq_zero.mpr v]

end Lax833301Proofs.PackingInstances
