import Lax833301.GapHardness

/-!
---
title: A constant-factor approximation would imply P equals NP
type: corollary
---
For each $c\ge1$ one can fix $k,p$ so that a polynomial-time test separating
the two promised ranges on supplied width-$p$ decompositions implies
$\mathrm P=\mathrm{NP}$. A $c$-approximation yields this test by comparing
the width it returns with $ck$.
-/

namespace Lax833301.Approximation

open Instances Lax228581.TwinWidth Lax434930.PolynomialTime Lax434930.NondeterministicPolynomialTime

def Separates (L : Language) (c : ℝ) (k p : ℕ) : Prop := ∀ J : Input, J.Bounded p →
  (twinWidth J.graph ≤ k → J.bits ∈ L) ∧ (c*k < (twinWidth J.graph : ℝ) → J.bits ∉ L)

axiom fixed_factor (c : ℝ) (hc : 1 ≤ c) : ∃ k p : ℕ, 0 < k ∧ 0 < p ∧
  ∀ L : Language, L ∈ P → Separates L c k p → P = NP

end Lax833301.Approximation
