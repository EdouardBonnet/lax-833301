import Lax833301.RedCounting
import Mathlib.Tactic

namespace Lax833301Proofs.RedCounting

open Lax833301.Realization Lax833301.RedCounting

/--
---
conclusion: Lax833301.RedCounting.projection
---
Extend each assignment of the pinned bits by zeros. Distinct assignments
must reach distinct parts of the partition.
-/
theorem projection {t : ℕ} {P : Type} (part : Bits t → P) :
    2 ^ (pinned part).card ≤ (classes part).card := by
  classical
  let extend (x : (pinned part) → Bool) : Bits t :=
    fun j => if h : j ∈ pinned part then x ⟨j,h⟩ else false
  let send (x : (pinned part) → Bool) : classes part :=
    ⟨part (extend x), Finset.mem_image.mpr ⟨_,Finset.mem_univ _,rfl⟩⟩
  have inj : Function.Injective send := by
    intro x y eq
    have same : part (extend x) = part (extend y) := congrArg Subtype.val eq
    funext j
    have stable : ¬ Mixed part j := (Finset.mem_filter.mp j.property).2
    by_contra ne
    apply stable
    exact ⟨extend x,extend y,same,by simpa [extend,j.property] using ne⟩
  simpa using Fintype.card_le_of_injective send inj

private noncomputable def varying {t : ℕ} {P : Type} (part : Bits t → P) : Finset (Fin t) :=
  Finset.univ \ pinned part

private theorem varying_mem {t : ℕ} {P : Type} {part : Bits t → P} {j : Fin t} :
    j ∈ varying part ↔ Mixed part j := by classical simp [varying,pinned]

private theorem many {t w l : ℕ} {P : Type} (part : Bits t → P)
    (small : (classes part).card ≤ w+2) (hl : w+2 < 2^(l+1)) :
    t-l ≤ (varying part).card := by
  classical
  have power := ((Lax833301.RedCounting.projection part).trans small).trans_lt hl
  have pins : (pinned part).card ≤ l := by
    by_contra! h
    exact power.not_ge (Nat.pow_le_pow_right (by decide : 0 < 2) h)
  simpa [varying, Finset.card_sdiff_of_subset] using Nat.sub_le_sub_left pins t

private theorem column {b t w : ℕ} (O : Observation b t w) (j : Fin t) :
    (Finset.univ.filter (fun m => j ∈ varying (O.marker m))).card ≤ w := by
  classical
  let M := Finset.univ.filter (fun m => j ∈ varying (O.marker m))
  have choices (m : M) : ∃ x, O.marker m x ∈ O.red j := by
    obtain ⟨x,y,same,diff⟩ := varying_mem.mp (Finset.mem_filter.mp m.property).2
    exact ⟨x,O.witnesses m j x y same diff⟩
  choose x hx using choices
  let witness (m : M) : O.red j := ⟨O.marker m (x m),hx m⟩
  have inj : Function.Injective witness := fun m m' h =>
    Subtype.ext (O.apart m m' (x m) (x m') (congrArg Subtype.val h))
  exact (show M.card ≤ (O.red j).card by simpa using Fintype.card_le_of_injective witness inj).trans (O.degree j)

/--
---
conclusion: Lax833301.RedCounting.bound
---
For each interval at least $t-\ell$ opening bits vary. Each of the $t$
groups at every such index varies in at least $t-\ell$ positions. Summing
by designated vertex instead counts at most $tw$ incidences.
-/
theorem bound {b t w l : ℕ} (O : Observation b t w) (ht : 0 < t) (hl : w+2 < 2^(l+1)) :
    b * (t-l)^2 ≤ w := by
  classical
  let row (m : Marker b t) := (varying (O.marker m)).card
  have rowLower (a : Fin b) (i : Fin t) (hi : i ∈ varying (O.opening a)) (k : Fin t) :
      t-l ≤ row (a,i,k) := many _ (O.groupSmall a i k (varying_mem.mp hi)) hl
  have interval (a : Fin b) : t*(t-l)^2 ≤ ∑ i : Fin t, ∑ k : Fin t, row (a,i,k) := by
    let V := varying (O.opening a)
    have h₁ : (t-l)*(t*(t-l)) ≤ V.card*(t*(t-l)) :=
      Nat.mul_le_mul_right _ (many _ (O.openingSmall a) hl)
    have h₂ : (∑ _i ∈ V, ∑ _k : Fin t, (t-l)) ≤ ∑ i ∈ V, ∑ k : Fin t, row (a,i,k) :=
      Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun k _ => rowLower a i hi k
    have h₃ : (∑ i ∈ V, ∑ k : Fin t, row (a,i,k)) ≤ ∑ i : Fin t, ∑ k : Fin t, row (a,i,k) :=
      Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at h₂
    exact (by ring : t*(t-l)^2 = (t-l)*(t*(t-l))) ▸ h₁.trans (h₂.trans h₃)
  have lower : b*(t*(t-l)^2) ≤ ∑ m : Marker b t, row m := by
    have h := Finset.sum_le_sum (s := Finset.univ) (fun a _ => interval a)
    simpa [Fintype.sum_prod_type,row] using h
  have upper : (∑ m : Marker b t, row m) ≤ t*w := by
    have h := Finset.sum_le_sum (s := Finset.univ) (fun j _ => column O j)
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at h
    calc
      _ = ∑ m : Marker b t, ∑ j : Fin t, if j ∈ varying (O.marker m) then 1 else 0 := by
        congr 1
        funext m
        simp [row]
      _ = ∑ j : Fin t, ∑ m : Marker b t, if j ∈ varying (O.marker m) then 1 else 0 := Finset.sum_comm
      _ ≤ _ := by simpa [Finset.sum_boole] using h
  exact Nat.le_of_mul_le_mul_left (by
    calc t*(b*(t-l)^2) = b*(t*(t-l)^2) := by ring
         _ ≤ t*w := lower.trans upper) ht

end Lax833301Proofs.RedCounting
