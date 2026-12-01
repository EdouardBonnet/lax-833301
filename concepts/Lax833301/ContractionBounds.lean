import Lax833301.GraphOutput
import Lax833301.SerialOrder

/-!
---
title: Reading and constructing contraction sequences
type: lemma
---
A low-width contraction sequence orders the expanded events by the first
time a fiber meets at most $w+2$ parts. If $w+2<2^{\ell+1}$, each active
interval on a coordinate contributes at least $(t-\ell)^2$ to the average
red degree there. Conversely, a successful template order with bounded
frontier gives a sequence of width at most $11t^2+A_dt$.
-/

namespace Lax833301.ContractionBounds

open Schedules Expansion Tracks ThreePartition Instances GraphOutput Lax228581.TwinWidth

axiom read (I : Instance) (d t w l : ℕ) (J : Input) (hJ : Represents I d t J)
    (ht : 0 < t) (codes : t^2 < 2^t) (start : w+3 < 2^t)
    (bits : w+2 < 2^(l+1)) (hl : l < t) (low : twinWidth J.graph ≤ w) :
  ∃ f : Clock (template I) d, Legal (template I) d f ∧
    ∀ z q, load (template I) d f z q * (t-l)^2 ≤ w

axiom contract (d B : ℕ) (hd : 0 < d) : ∃ A : ℕ,
  ∀ (I : Instance) (time : (template I).Event → ℕ),
  Function.Injective time → (template I).Respects time →
  (∀ z, (template I).frontier time z ≤ B) →
  let order := SerialOrder.run (template I) time d 0
  Legal (template I) d order → (∀ z q, load (template I) d order z q ≤ 11) →
  (∀ z, SerialOrder.total (template I) d order z ≤ 11*d+1) →
  ∀ (t : ℕ) (J : Input), 0 < t → t^2 < 2^t → Represents I d t J →
    twinWidth J.graph ≤ 11*t^2 + A*t

end Lax833301.ContractionBounds
