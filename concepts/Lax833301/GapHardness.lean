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

Four statements are open in the proof network: the classical hardness of
unary 3-Partition, the construction of a successful bounded-frontier
schedule from a partition, the polynomial-time graph writer with its
skeleton decomposition, and the positive-case contraction sequence.
The converse scheduling reduction and the extraction of first-compression
observations have proofs, as do the recursive load bounds, red-neighbor
count, lift of skeleton bags, and final choice of constants.
-/

namespace Lax833301.GapHardness

axiom hardness (c : ℝ) (hc : 1 ≤ c) :
  ∃ k p : ℕ, 0 < k ∧ 0 < p ∧ Instances.GapHard c k p

end Lax833301.GapHardness
