import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
---
title: Choosing the amplification depth and the fiber size
type: lemma
---
Choose $d=2D$ with $D>12c$. For each overhead $A$ one can then choose $t$
large enough that the positive width is at most $12t^2$ and a load of
$d+1$ exceeds the width budget $Dt^2$, even after the loss from pinned bits.
-/

namespace Lax833301.Constants

axiom depth (c : ℝ) (hc : 1 ≤ c) : ∃ D : ℕ, 0 < D ∧ 12*c < D

axiom fiber (D A : ℕ) (hD : 0 < D) : ∃ t l : ℕ,
  0 < t ∧ A ≤ t ∧ t^2 < 2^t ∧ D*t^2+3 < 2^t ∧ D*t^2+2 < 2^(l+1) ∧
  l < t ∧ D*t^2 < (2*D+1)*(t-l)^2

end Lax833301.Constants
