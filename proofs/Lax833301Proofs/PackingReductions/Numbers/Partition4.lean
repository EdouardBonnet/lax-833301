import Lax833301Proofs.PackingReductions.Core
import Lax833301Proofs.PackingReductions.Numbers.Defs

/- Adapted from Dominik Peters, HardnessReductionsLean, revision 786ea48.
   The MIT license and copyright notice appear in the repository LICENSE. -/

set_option autoImplicit true


namespace Lax833301Proofs.PackingReductions

/-- 4-PARTITION: can the indices be split into parts of size exactly four,
each part's entries summing to the target? -/
def FOUR_PARTITION : Problem NumberTargetInstance := fun x ↦
  ∃ parts : Finset (Finset (Fin x.nums.length)),
    IsSizedPartition (fun i ↦ x.nums[i.1]) 4 x.target parts

/-- The Garey–Johnson side conditions on a 4-PARTITION instance: every size
lies strictly between `B/5` and `B/3` (phrased multiplicatively, so no
division appears), and the sizes total `m·B` where `m` is the number of
parts a partition must have (`4·m` numbers, so `4·sum = length·B`). -/
def FourPartitionWindow (x : NumberTargetInstance) : Prop :=
  (∀ a ∈ x.nums, x.target < 5 * a ∧ 3 * a < x.target) ∧
    4 * x.nums.sum = x.nums.length * x.target

instance : DecidablePred FourPartitionWindow := fun x ↦ by
  unfold FourPartitionWindow
  infer_instance

end Lax833301Proofs.PackingReductions
