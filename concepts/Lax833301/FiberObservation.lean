import Lax833301.GraphOutput
import Lax833301.RedCounting

/-!
---
title: Partitions at the first compressed fibers
type: lemma
---
In a width-$w$ sequence let the time of an event be the first index at which
one fiber meets at most $w+2$ parts. Along each arc these times increase.
At a cut, the opening fibers and marker groups of the active intervals on a
coordinate give an observation of the red neighborhoods at that coordinate.
-/

namespace Lax833301.FiberObservation

open Expansion Tracks ThreePartition Instances GraphOutput RedCounting Lax228581.TwinWidth

axiom observe (I : Instance) (d t w : ℕ) (J : Input) (hJ : Represents I d t J)
    (ht : 0 < t) (codes : t^2 < 2^t) (start : w+3 < 2^t) (low : twinWidth J.graph ≤ w) :
  ∃ f : Clock (template I) d, Legal (template I) d f ∧
    ∀ z q, Nonempty (Observation (load (template I) d f z q) t w)

end Lax833301.FiberObservation
