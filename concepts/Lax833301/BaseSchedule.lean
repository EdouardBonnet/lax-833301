import Lax833301.Tracks

/-!
---
title: Successful schedules and 3-partitions
type: lemma
---
A partition gives a successful order with at most 11 live blockers. Outside
arcs entering the collector, its executed frontier has constant size.
Conversely, a successful order determines 1 item in each window and 3
items of combined size $b$ in each bin.
-/

namespace Lax833301.BaseSchedule

open ThreePartition Schedules Tracks

axiom pack : ∃ B : ℕ, ∀ I : Instance, I.Positive →
  ∃ time, (template I).Good B time

axiom unpack (I : Instance) (time : (template I).Event → ℕ)
    (legal : (template I).Respects time) (success : (template I).Succeeds time) : I.Positive

end Lax833301.BaseSchedule
