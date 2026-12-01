import Lax833301.FiberObservation
import Lax833301.ContractionBounds

namespace Lax833301Proofs.Reading

open Lax833301 Lax833301.Expansion Lax833301.Tracks Lax833301.ThreePartition
open Lax833301.Instances Lax833301.GraphOutput Lax228581.TwinWidth

/--
---
conclusion: Lax833301.ContractionBounds.read
---
Read the times from the first compressed fibers. Apply the marker incidence
bound separately at each cut and for each coordinate.
-/
theorem read (I : Instance) (d t w l : ℕ) (J : Input) (hJ : Represents I d t J)
    (ht : 0 < t) (codes : t^2 < 2^t) (start : w+3 < 2^t)
    (bits : w+2 < 2^(l+1)) (_hl : l < t) (low : twinWidth J.graph ≤ w) :
    ∃ f : Clock (template I) d, Legal (template I) d f ∧
      ∀ z q, load (template I) d f z q * (t-l)^2 ≤ w := by
  obtain ⟨f,legal,obs⟩ := FiberObservation.observe I d t w J hJ ht codes start low
  exact ⟨f,legal,fun z q => (obs z q).elim (fun O => RedCounting.bound O ht bits)⟩

end Lax833301Proofs.Reading
