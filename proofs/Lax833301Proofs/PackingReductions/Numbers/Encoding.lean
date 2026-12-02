import Lax833301Proofs.PackingReductions.Cert.Language

import Lax833301Proofs.PackingReductions.Numbers.Partition4
import Lax833301Proofs.PackingReductions.Numbers.Partition3

import Lax833301Proofs.PackingReductions.Numbers.Unary.Code

/- Adapted from Dominik Peters, HardnessReductionsLean, revision 786ea48.
   The MIT license and copyright notice appear in the repository LICENSE. -/

set_option autoImplicit true


namespace Lax833301Proofs.PackingReductions
namespace Cert

abbrev NumberTargetUnaryTy : Ty := .pair (.list Ty.unary) Ty.unary

/-- Decode a concrete unary number-target instance: every number is read off
as a length (`unaryVal`). Total, and junk-free: any list of any lists of
booleans means something. -/
def decodeNumberTargetUnary (x : NumberTargetUnaryTy.denote) :
    NumberTargetInstance :=
  ⟨x.1.map unaryVal, unaryVal x.2⟩

/-- The list of unary numbers. -/
def ntuNums : Code NumberTargetUnaryTy (.list .unary) := .fst

/-- The unary target. -/
def ntuTarget : Code NumberTargetUnaryTy .unary := .snd

/-- The target's value, in binary — the form comparisons need. -/
def ntuTargetVal : Code NumberTargetUnaryTy .nat := .comp ntuTarget unaryToNat

/-- How many numbers there are. -/
def ntuLen : Code NumberTargetUnaryTy .nat := .comp ntuNums .listLen

/-- The total of the numbers, in binary. -/
def ntuTotal : Code NumberTargetUnaryTy .nat :=
  .comp (.comp ntuNums (.listMap unaryToNat)) .listSum

namespace Concrete

def FOUR_PARTITION_UNARY : Problem NumberTargetUnaryTy.denote :=
  Lax833301Proofs.PackingReductions.FOUR_PARTITION.comap decodeNumberTargetUnary

def FOUR_PARTITION_UNARY_WINDOW : Problem NumberTargetUnaryTy.denote :=
  (Lax833301Proofs.PackingReductions.FOUR_PARTITION.restrict FourPartitionWindow).comap
    decodeNumberTargetUnary

def THREE_PARTITION_UNARY : Problem NumberTargetUnaryTy.denote :=
  Lax833301Proofs.PackingReductions.THREE_PARTITION.comap decodeNumberTargetUnary

def THREE_PARTITION_UNARY_WINDOW : Problem NumberTargetUnaryTy.denote :=
  (Lax833301Proofs.PackingReductions.THREE_PARTITION.restrict ThreePartitionWindow).comap
    decodeNumberTargetUnary

end Concrete

end Cert
end Lax833301Proofs.PackingReductions
