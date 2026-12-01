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

# Proof dependencies

The deduction uses the classical hardness of unary 3-Partition, the two
directions of the base scheduling reduction, the polynomial-time writer for
the expanded skeleton and graph, the extraction of first-compression
observations, and the construction of a contraction sequence in the
positive case. These six statements are open in the proof network.
The recursive load bounds, the red-neighbor count, the lift of skeleton bags,
and the final choice of constants have separate proofs.
-/

namespace Lax833301.GapHardness

axiom hardness (c : ℝ) (hc : 1 ≤ c) :
  ∃ k p : ℕ, 0 < k ∧ 0 < p ∧ Instances.GapHard c k p

end Lax833301.GapHardness
