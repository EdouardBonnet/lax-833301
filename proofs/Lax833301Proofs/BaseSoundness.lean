import Lax833301Proofs.TrackSizes

namespace Lax833301Proofs.BaseSoundness

open Lax833301 Lax833301.ThreePartition Lax833301.Tracks Lax833301.Schedules
open Lax833301Proofs.TrackStructure Lax833301Proofs.TrackClocks Lax833301Proofs.TrackNames Lax833301Proofs.TrackSizes

/-- Restrict a bijection to one consecutive block in its target. -/
private lemma card_block {X : Type} [Fintype X] {m n w : ℕ} (e : X ≃ Fin n) (f : X → Fin m)
    (hn : n = m*w) (bounds : ∀ x, (f x).val*w ≤ (e x).val ∧ (e x).val < ((f x).val+1)*w)
    (j : Fin m) [Fintype {x // f x = j}] : Fintype.card {x // f x = j} = w := by
  let g (x : {x // f x = j}) : Fin w := ⟨(e x.val).val-j.val*w,by
    have ⟨a,h⟩ := bounds x.val; rw [x.property] at a; rw [x.property,Nat.add_mul,one_mul] at h; omega⟩
  have inj : Function.Injective g := by
    intro x y eq; apply Subtype.ext; apply e.injective; apply Fin.ext
    have a := (bounds x.val).1; rw [x.property] at a
    have b := (bounds y.val).1; rw [y.property] at b
    have same := congrArg Fin.val eq; change (e x.val).val-_ = (e y.val).val-_ at same; omega
  have surj : Function.Surjective g := by
    intro k
    have blockEnd := Nat.mul_le_mul_right w j.isLt
    let v : Fin n := ⟨j.val*w+k.val,by rw [hn]; rw [Nat.succ_mul] at blockEnd; have := k.isLt; omega⟩
    let x := e.symm v
    have ex : e x = v := e.apply_symm_apply v
    have ⟨a,b⟩ := bounds x; rw [ex] at a b
    have belongs : f x = j := by
      apply Fin.ext; rcases lt_trichotomy (f x).val j.val with lt | eq | gt
      · have hh := Nat.mul_le_mul_right w lt; change j.val*w+k.val < _ at b
        exact False.elim (b.not_ge (hh.trans (Nat.le_add_right _ _)))
      · exact eq
      · have hh := Nat.mul_le_mul_right w gt; rw [Nat.succ_mul] at hh
        change _ ≤ j.val*w+k.val at a; have := k.isLt; omega
    refine ⟨⟨x,belongs⟩,Fin.ext ?_⟩; change (e x).val-_ = k.val; rw [ex]; dsimp [v]; omega
  simpa using Fintype.card_congr (Equiv.ofBijective g ⟨inj,surj⟩)

/--
---
conclusion: Lax833301.BaseSchedule.unpack
---
Each item fills all the name stages of its window. Distinct binary names
therefore occupy distinct windows. The alternating letters biject with all
size slots, and the three windows of each bin use exactly its slots.
-/
theorem unpack (I : Instance) (time : (template I).Event → ℕ)
    (legal : (template I).Respects time) (success : (template I).Succeeds time) : I.Positive := by
  classical
  let S := ofClock I time legal success
  let windows := Equiv.ofBijective (window S) (Finite.injective_iff_bijective.mp (one_per_window S))
  have size : Fintype.card (Letter I) = Fintype.card (Fin (slots I)) := by
    simp only [Letter,Fintype.card_sigma,Fintype.card_fin,← Finset.mul_sum,I.total,slots]; ring
  let letters := Equiv.ofBijective (slot S) ((Fintype.bijective_iff_injective_and_card _).mpr ⟨slot_inj S,size⟩)
  refine ⟨bin S,fun j => ⟨?_,?_⟩⟩
  · rw [← Fintype.card_subtype]
    apply card_block windows (bin S) (by dsimp [items]; omega)
    intro i; change (window S i).val/3*3 ≤ (window S i).val ∧ (window S i).val < ((window S i).val/3+1)*3
    omega
  · have count := card_block letters (fun l : Letter I => bin S l.1) (w := 2*I.b) (by dsimp [slots]; ring) (slot_bin S) j
    let unpackLetters : {l : Letter I // bin S l.1 = j} ≃ (Σ i : {i // bin S i = j}, Fin (2*I.size i.val)) := {
      toFun := fun l => ⟨⟨l.val.1,l.property⟩,l.val.2⟩
      invFun := fun ⟨i,k⟩ => ⟨⟨i.val,k⟩,i.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
    rw [Fintype.card_congr unpackLetters,Fintype.card_sigma] at count
    simp only [Fintype.card_fin,← Finset.mul_sum] at count
    have amounts : ∑ i : {i // bin S i = j}, I.size i.val = I.b := by omega
    exact (Finset.sum_subtype _ (p := fun i => bin S i = j) (fun x => by simp) I.size).trans amounts

end Lax833301Proofs.BaseSoundness
