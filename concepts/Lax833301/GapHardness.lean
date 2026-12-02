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

The formal deduction uses three statements whose proofs are still open in
the archive. These are the hardness of unary 3-Partition, the
polynomial-time graph writer, and
the positive-case contraction sequence. Both directions of the base
scheduling reduction, the recursive load bounds, the extraction and
counting of red neighbors, the bounded skeleton decomposition on all inputs,
the lift of its bags, and the final choice of constants have separate proofs.
-/

namespace Lax833301.GapHardness

axiom hardness (c : ℝ) (hc : 1 ≤ c) :
  ∃ k p : ℕ, 0 < k ∧ 0 < p ∧ Instances.GapHard c k p

end Lax833301.GapHardness
