import Lax833301.Amplification
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace Lax833301Proofs.Amplification

open Lax833301.Schedules Lax833301.Expansion

/--
---
conclusion: Lax833301.Amplification.peak
---
Sample a high-load cut independently in each child. These cuts respect the
external precedences. A failed probe of the sampled order adds a parent
blocker of the right type to the selected child's load.
-/
theorem peak (T : Template)
    (fails : ∀ time, T.Respects time → ¬ T.Succeeds time) (d : ℕ)
    (f : Clock T d) (h : Legal T d f) :
    ∃ z q, f (terminal T d false) ≤ z ∧ z ≤ f (terminal T d true) ∧
      d + 1 ≤ load T d f z q := by
  classical
  induction d with
  | zero =>
    change f false < f true at h
    exact ⟨f false, (), le_rfl, Nat.le_of_lt h, by simp [load, h]⟩
  | succ d ih =>
    obtain ⟨kids, arcs, span⟩ := h
    choose z q left right high using fun p => ih (child f p) (kids p)
    let time : T.Event → ℕ := Sum.elim (fun v => f (.inl v)) z
    have portion (v : T.Event) :
        f (port T d v false) ≤ time v ∧ time v ≤ f (port T d v true) := by
      cases v with
      | inl v => exact ⟨le_rfl, le_rfl⟩
      | inr p => exact ⟨left p, right p⟩
    have respects : T.Respects time := fun u v huv =>
      lt_of_le_of_lt (portion u).2 (lt_of_lt_of_le (arcs u v huv) (portion v).1)
    have failed := fails time respects
    simp only [Template.Succeeds, not_forall, not_not] at failed
    obtain ⟨p,i,color,active⟩ := failed
    have one : 0 < T.count (fun v => f (.inl v)) (z p) (fun b => T.color b = T.test p) := by
      simp only [Template.count, Finset.card_pos, Finset.filter_nonempty_iff, Finset.mem_univ, true_and]
      exact ⟨i, active, color⟩
    have term := Finset.single_le_sum (f := fun a : T.Probe =>
      if T.test a = T.test p then load T d (child f a) (z p) (q p) else 0)
      (fun a _ => Nat.zero_le _) (Finset.mem_univ p)
    simp only at term
    refine ⟨z p, (T.test p,q p), (span (.inr (p,terminal T d false))).1.trans (left p),
      (right p).trans (span (.inr (p,terminal T d true))).2, ?_⟩
    change d+1+1 ≤ T.count _ _ _ + _
    have hp := (high p).trans term
    omega

end Lax833301Proofs.Amplification
