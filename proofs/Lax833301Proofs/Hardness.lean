import Lax833301.GapHardness
import Lax833301.Constants
import Lax833301.Amplification
import Lax833301.BaseSchedule
import Lax833301.ContractionBounds
import Lax434930Proofs.PolynomialComposition
import Mathlib.Tactic

namespace Lax833301Proofs.Hardness

open Lax833301 Lax833301.Instances Lax228581.TwinWidth

/--
---
conclusion: Lax833301.GapHardness.hardness
---
Fix the depth before choosing the fiber size. Compose the reduction to unary
3-Partition with the graph writer. A positive instance gives a sequence of
width at most $12t^2$. For a negative instance a putative sequence of width
$Dt^2$ would yield a schedule whose peak conflicts with the red-degree bound.
-/
theorem hardness (c : ℝ) (hc : 1 ≤ c) :
    ∃ k p : ℕ, 0 < k ∧ 0 < p ∧
      NPHardToDistinguish
        (onInputs := SuppliedPathDecompositionHasWidthAtMost p)
        (yes := fun G => twinWidth G ≤ k)
        (no := fun G => twinWidth G > c * k) := by
  obtain ⟨D,hD,ratio⟩ := Constants.depth c hc
  have hd : 0 < 2*D := by omega
  obtain ⟨B,pack⟩ := BaseSchedule.pack
  obtain ⟨A,contract⟩ := ContractionBounds.contract (2*D) B hd
  obtain ⟨t,l,ht,overhead,codes,start,bits,hl,margin⟩ := Constants.fiber D A hD
  obtain ⟨p,F,⟨polyF⟩,write⟩ := GraphOutput.write (2*D) t hd ht
  refine ⟨12*t^2,p+1,by positivity,by omega,?_⟩
  intro L hL
  obtain ⟨f,⟨polyf⟩,reduce⟩ := ThreePartition.hardness L hL
  refine ⟨F ∘ f, Lax434930Proofs.PolynomialComposition.comp polyf polyF, ?_⟩
  intro x
  obtain ⟨I,hI,iffI⟩ := reduce x
  obtain ⟨J,hJ,path,rep⟩ := write I
  refine ⟨J, by simpa only [Function.comp_apply,hI] using hJ,
    fun j => (path j).trans (by omega), ?_, ?_⟩
  · intro yes
    obtain ⟨time,good⟩ := pack I (iffI.mp yes)
    obtain ⟨legal,load,total⟩ := SerialOrder.bounds (Tracks.template I) B time good (2*D)
    have bound := contract I time good.injective good.respects good.boundary legal load total t J ht codes rep
    have := Nat.mul_le_mul_right t overhead
    nlinarith
  · intro no
    have fail : ∀ time, (Tracks.template I).Respects time → ¬ (Tracks.template I).Succeeds time :=
      fun time legal ok => no (iffI.mpr (BaseSchedule.unpack I time legal ok))
    have above : D*t^2 < twinWidth J.graph := by
      by_contra! low
      obtain ⟨time,legal,upper⟩ := ContractionBounds.read I (2*D) t (D*t^2) l J rep
        ht codes start bits hl low
      obtain ⟨z,q,_,_,peak⟩ := Amplification.peak (Tracks.template I) fail (2*D) time legal
      exact (Nat.not_le_of_gt margin) ((Nat.mul_le_mul_right ((t-l)^2) peak).trans (upper z q))
    have rt : (0:ℝ) < (t:ℝ)^2 := by positivity
    have strict := mul_lt_mul_of_pos_right ratio rt
    have aboveR : (D:ℝ)*(t:ℝ)^2 < (twinWidth J.graph : ℝ) := by exact_mod_cast above
    push_cast
    linarith

end Lax833301Proofs.Hardness
