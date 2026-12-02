import Lax833301Proofs.PackingReductions.Cert.Language

/- Adapted from Dominik Peters, HardnessReductionsLean, revision 786ea48.
   The MIT license and copyright notice appear in the repository LICENSE. -/

set_option autoImplicit true


namespace Lax833301Proofs.PackingReductions
namespace Cert

variable {σ τ ρ : Ty}

/-- A reduction between problems on concrete instances, certified
polynomial-time by construction: the instance map is a program of the builder
language. -/
structure CertifiedReduction (P : Problem σ.denote) (Q : Problem τ.denote) where
  /-- The instance map, as a program. -/
  code : Code σ τ
  /-- The program is a correct reduction. -/
  correct : ∀ x, P x ↔ Q (code.eval x)

namespace CertifiedReduction

variable {P : Problem σ.denote} {Q : Problem τ.denote} {R : Problem ρ.denote}

/-- Every certified reduction is in particular a plain reduction. -/
def toReduction (r : CertifiedReduction P Q) : P ⟶ᵣ Q :=
  ⟨r.code.eval, r.correct⟩

/-- Certified reductions compose; the certificate of the composite is the
composite program. -/
def comp (r : CertifiedReduction P Q) (s : CertifiedReduction Q R) :
    CertifiedReduction P R where
  code := .comp r.code s.code
  correct x := (r.correct x).trans (s.correct _)

end CertifiedReduction

end Cert
end Lax833301Proofs.PackingReductions
