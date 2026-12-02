import Lax833301Proofs.TrackClocks

namespace Lax833301Proofs.Placement

open Lax833301.ThreePartition Lax833301.Tracks Lax833301Proofs.TrackStructure

/-- Item positions in window order and the first size-slot index at each boundary. -/
structure Layout (I : Instance) where
  pos : Fin (items I) ≃ Fin (items I)
  cut : ℕ → ℕ
  first : cut 0 = 0
  step : ∀ i : Fin (items I), cut ((pos i).val+1) = cut (pos i).val + 2*I.size i
  bins : ∀ j, j ≤ I.m → cut (3*j) = 2*j*I.b

variable {I : Instance}

noncomputable def fromPartition (positive : I.Positive) : Layout I := by
  classical
  let f := positive.choose; have spec := positive.choose_spec
  let order (j : Fin I.m) : {i // f i = j} ≃ Fin 3 := Fintype.equivFinOfCardEq (by rw [Fintype.card_subtype]; exact (spec j).1)
  let e := ((Equiv.sigmaFiberEquiv f).symm.trans (Equiv.sigmaCongrRight order)).trans
    ((Equiv.sigmaEquivProd (Fin I.m) (Fin 3)).trans (finProdFinEquiv.trans (finCongr (Nat.mul_comm I.m 3))))
  have chart (i : Fin (items I)) : (e i).val = (order (f i) ⟨i,rfl⟩).val + 3*(f i).val := rfl
  let cut (j : ℕ) := ∑ i, if (e i).val < j then 2*I.size i else 0
  have segment {a b : ℕ} (h : a ≤ b) : cut b = cut a + ∑ i, if a ≤ (e i).val ∧ (e i).val < b then 2*I.size i else 0 := by
    dsimp [cut]; rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro i _; split_ifs <;> omega
  refine ⟨e,cut,by simp [cut],?_,?_⟩
  · intro i; rw [segment (Nat.le_succ _)]
    congr 1
    have one (j : Fin (items I)) : ((e i).val ≤ (e j).val ∧ (e j).val < (e i).val+1) ↔ j = i := by
      constructor
      · rintro ⟨a,b⟩; apply e.injective; apply Fin.ext; omega
      · rintro rfl; omega
    simp only [one]; simp
  · intro j hj
    induction j with
    | zero => simp [cut]
    | succ j ih =>
      have hj' : j < I.m := by omega
      have same (i : Fin (items I)) : 3*j ≤ (e i).val ∧ (e i).val < 3*(j+1) ↔ f i = ⟨j,hj'⟩ := by
        rw [chart,Fin.ext_iff]; have := (order (f i) ⟨i,rfl⟩).isLt; change _ ↔ (f i).val = j; omega
      have add := segment (a := 3*j) (b := 3*(j+1)) (by omega)
      rw [ih hj'.le] at add
      simp only [same,← Finset.sum_filter] at add
      have part := (spec ⟨j,hj'⟩).2
      change ∑ i ∈ Finset.univ.filter (fun i => f i = ⟨j,hj'⟩), I.size i = I.b at part
      rw [← Finset.mul_sum,part] at add
      rw [add]; ring

variable (P : Layout I)

lemma last : P.cut (items I) = slots I := by simpa [items,slots] using P.bins I.m le_rfl

lemma strict {a b : ℕ} (hab : a < b) (hb : b ≤ items I) : P.cut a < P.cut b := by
  apply Lax833301Proofs.TrackClocks.walk_lt (n := items I+1) _ hab (by omega)
  intro k hk
  let v : Fin (items I) := ⟨k,by omega⟩; let i := P.pos.symm v
  have h := P.step i; have eq : P.pos i = v := P.pos.apply_symm_apply _
  rw [eq] at h; change P.cut (k+1) = P.cut k + 2*I.size i at h
  have := I.large i; omega

lemma mono {a b : ℕ} (hab : a ≤ b) (hb : b ≤ items I) : P.cut a ≤ P.cut b := by
  rcases eq_or_lt_of_le hab with rfl | h; exact le_rfl; exact (strict P h hb).le

end Lax833301Proofs.Placement
