import Mathlib.Data.List.Basic

/- Adapted from Dominik Peters, HardnessReductionsLean, revision 786ea48.
   The MIT license and copyright notice appear in the repository LICENSE. -/

set_option autoImplicit true


namespace Lax833301Proofs.PackingReductions
namespace Cert

/-- The value of a unary-encoded number: the length of the list. Total and
junk-tolerant: any list of booleans decodes, its entries ignored — the
decode-totality convention of the library, applied to numbers. -/
def unaryVal (u : List Bool) : ℕ := u.length

@[simp] theorem unaryVal_nil : unaryVal [] = 0 := rfl

@[simp] theorem unaryVal_replicate (n : ℕ) (b : Bool) :
    unaryVal (List.replicate n b) = n := List.length_replicate

theorem unaryVal_append (u v : List Bool) :
    unaryVal (u ++ v) = unaryVal u + unaryVal v := List.length_append

end Cert
end Lax833301Proofs.PackingReductions
