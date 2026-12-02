import Lax833301.Instances

/-!
---
title: Constant-factor hardness at bounded pathwidth
type: theorem
---
For each fixed real $c\ge 1$ there are positive integers $k,p$ such that it
is NP-hard to distinguish graphs of twin-width at most $k$ from graphs of
twin-width greater than $ck$. A path decomposition of width at most $p$ is
part of the input on both sides of the promise.

-/

namespace Lax833301.GapHardness

axiom hardness (c : ℝ) (hc : 1 ≤ c) :
  ∃ k p : ℕ, 0 < k ∧ 0 < p ∧ Instances.GapHard c k p

end Lax833301.GapHardness
