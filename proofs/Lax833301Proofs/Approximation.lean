import Lax833301.Approximation
import Lax434930.BasicProperties
import Lax434930Proofs.PolynomialComposition

namespace Lax833301Proofs.Approximation

open Lax833301 Lax833301.Approximation Lax434930.PolynomialTime Lax434930.NondeterministicPolynomialTime

/--
---
conclusion: Lax833301.Approximation.fixed_factor
---
Compose a hypothetical polynomial-time separator with the promise reduction
for an arbitrary NP language.
-/
theorem fixed_factor (c : ℝ) (hc : 1 ≤ c) : ∃ k p : ℕ, 0 < k ∧ 0 < p ∧
    ∀ L : Language, L ∈ P → Separates L c k p → P = NP := by
  obtain ⟨k,p,hk,hp,hard⟩ := GapHardness.hardness c hc
  refine ⟨k,p,hk,hp,?_⟩
  intro L hL sep
  obtain ⟨dec,correct,⟨poly⟩⟩ := hL
  apply Set.Subset.antisymm Lax434930.BasicProperties.P_subset_NP
  intro A hA
  obtain ⟨f,⟨pf⟩,reduce⟩ := hard A hA
  refine ⟨dec ∘ f, ?_, Lax434930Proofs.PolynomialComposition.comp pf poly⟩
  intro x
  obtain ⟨J,eq,width,yes,no⟩ := reduce x
  rw [Function.comp_apply,correct,eq]
  by_cases hx : x ∈ A
  · exact iff_of_true ((sep J width).1 (yes hx)) hx
  · exact iff_of_false ((sep J width).2 (no hx)) hx

end Lax833301Proofs.Approximation
