import Lax833301Proofs.PackingReductions.Core
import Lax833301Proofs.PackingReductions.Numbers.Defs

/- Adapted from Dominik Peters, HardnessReductionsLean, revision 786ea48.
   The MIT license and copyright notice appear in the repository LICENSE. -/

set_option autoImplicit true


namespace Lax833301Proofs.PackingReductions

/-- 3-PARTITION: can the indices be split into parts of size exactly three,
each part's entries summing to the target? -/
def THREE_PARTITION : Problem NumberTargetInstance := fun x ↦
  ∃ parts : Finset (Finset (Fin x.nums.length)),
    IsSizedPartition (fun i ↦ x.nums[i.1]) 3 x.target parts

/-- The Garey–Johnson side conditions on a 3-PARTITION instance: every size
lies strictly between `B/4` and `B/2` (phrased multiplicatively, so no
division appears), and the sizes total `m·B` where `m` is the number of
parts a partition must have (`3·m` numbers, so `3·sum = length·B`). -/
def ThreePartitionWindow (x : NumberTargetInstance) : Prop :=
  (∀ a ∈ x.nums, x.target < 4 * a ∧ 2 * a < x.target) ∧
    3 * x.nums.sum = x.nums.length * x.target

instance : DecidablePred ThreePartitionWindow := fun x ↦ by
  unfold ThreePartitionWindow
  infer_instance

end Lax833301Proofs.PackingReductions
