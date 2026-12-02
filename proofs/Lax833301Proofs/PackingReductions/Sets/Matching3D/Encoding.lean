import Lax833301Proofs.PackingReductions.Cert.Language
import Lax833301Proofs.PackingReductions.Sets.Matching3D

/- Adapted from Dominik Peters, HardnessReductionsLean, revision 786ea48.
   The MIT license and copyright notice appear in the repository LICENSE. -/

set_option autoImplicit true


namespace Lax833301Proofs.PackingReductions
namespace Cert

/-- The concrete triple type: a triple of element indices. -/
abbrev TripleTy : Ty := .pair .nat (.pair .nat .nat)

/-- Concrete 3DM instances: `(ws, (xs, (ys, ts)))` — three element lists whose
*positions* are the elements of the three coordinates, and a list of index
triples. -/
abbrev Matching3DTy : Ty :=
  .pair (.list .nat) (.pair (.list .nat) (.pair (.list .nat) (.list TripleTy)))

/-- Decode a concrete 3DM instance. Each coordinate's element set is the
positions of its list; the available triples are the index triples that occur
in the triple list (out-of-range ones name nothing and are dropped). Total. -/
def decodeMatching3D (x : Matching3DTy.denote) : Matching3DInstance where
  W := Fin x.1.length
  X := Fin x.2.1.length
  Y := Fin x.2.2.1.length
  triples := Finset.univ.filter fun t ↦ ((t.1 : ℕ), (t.2.1 : ℕ), (t.2.2 : ℕ)) ∈ x.2.2.2

/-- Membership in the decoded triple set: a triple of positions is available
exactly when its index triple occurs in the concrete triple list. -/
theorem mem_decodeMatching3D_triples (x : Matching3DTy.denote)
    (t : Fin x.1.length × Fin x.2.1.length × Fin x.2.2.1.length) :
    t ∈ (decodeMatching3D x).triples ↔
      ((t.1 : ℕ), (t.2.1 : ℕ), (t.2.2 : ℕ)) ∈ x.2.2.2 :=
  -- term mode: the decoded field's `DecidablePred` instance is not reachable
  -- by `simp`, which skips instance arguments
  Finset.mem_filter_univ t

namespace Concrete

/-- 3-DIMENSIONAL MATCHING on concrete instances. -/
def MATCHING_3D : Problem Matching3DTy.denote :=
  Lax833301Proofs.PackingReductions.MATCHING_3D.comap decodeMatching3D

end Concrete

end Cert
end Lax833301Proofs.PackingReductions
