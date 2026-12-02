import Lax833301.Instances

/-!
---
title: Constant-Factor Hardness for Twin-Width in Graphs of Bounded Path-Width
type: theorem
---
For each fixed real $c\ge 1$ there are positive integers $k,p$ such that it
is NP-hard to distinguish graphs of twin-width at most $k$ from graphs of
twin-width greater than $ck$. A path decomposition of width at most $p$ is
part of the input on both sides of the promise.
-/

namespace Lax833301.GapHardness

open Lax833301.Instances Lax228581.TwinWidth

axiom hardness (c : ℝ) (hc : 1 ≤ c) :
  ∃ k p : ℕ, 0 < k ∧ 0 < p ∧
    NPHardToDistinguish
      (onInputs := SuppliedPathDecompositionHasWidthAtMost p)
      (yes := fun G => twinWidth G ≤ k)
      (no := fun G => twinWidth G > c * k)

end Lax833301.GapHardness
