import Lax833301Proofs.PackingReductions.Cert.Language
import Lax833301Proofs.PackingReductions.Logic.Sat.Encoding
import Lax833301Proofs.PackingReductions.Sets.Matching3D.Encoding

/- Adapted from Dominik Peters, HardnessReductionsLean, revision 786ea48.
   The MIT license and copyright notice appear in the repository LICENSE. -/

set_option autoImplicit true


namespace Lax833301Proofs.PackingReductions
namespace Cert

namespace SatToMatching3DCode

/-- The environment threaded through the gadget programs: `(variables, m)`. -/
abbrev EnvTy : Ty := .pair (.list .nat) .nat

/-- One (ignored) label per clause — a list of length `m`, used to size the
element lists. -/
def clauseUnits : Code SatTy (.list .nat) := .listMap (.const .nat 0)

/-- The variable slots: one per variable, plus the dummy slot that literals of
absent variables land on (`varSlot`). Length `n + 1`. -/
def slotsCode : Code SatTy (.list .nat) :=
  .comp (.pair varsCode (.const (.list .nat) [0])) .listAppend

/-- The two polarities. -/
def polsCode : Code SatTy (.list .nat) := .const (.list .nat) [0, 1]

/-- The environment `(variables, m)`. -/
def envCode : Code SatTy EnvTy := .pair varsCode .listLen

variable {α : Ty}

/-- The clause count `m`, read off the environment. -/
def envM : Code (.pair EnvTy α) .nat := .comp .fst .snd

/-- The variable count `n`, recomputed from the environment's variable list. -/
def envN : Code (.pair EnvTy α) .nat := .comp (.comp .fst .fst) .listLen

/-- A list of `l₁.length * l₂.length` ignored labels. -/
def unitsProd (l₁ l₂ : Code SatTy (.list .nat)) : Code SatTy (.list .nat) :=
  .comp (.pair l₁ l₂) (.comp Code.cross (.listMap (.const .nat 0)))

/-- The external elements: one per (variable slot, clause, polarity), so
`(n + 1) * (m * 2)` of them. -/
def extElems : Code SatTy (.list .nat) :=
  unitsProd slotsCode (unitsProd clauseUnits polsCode)

/-- The internal elements: the `(n + 1) * m` truth-setting ring elements, then
the `m` clause-testing elements, then the `m * n` garbage-collection
elements. -/
def slotElems : Code SatTy (.list .nat) :=
  .comp (.pair (unitsProd slotsCode clauseUnits)
      (.comp (.pair clauseUnits (unitsProd clauseUnits varsCode)) .listAppend))
    .listAppend

/-- The external element `(i, j, b)`, numbered `2 * (m * i + j) + b`. -/
def extIdxOf {σ : Ty} (m i j b : Code σ .nat) : Code σ .nat :=
  Code.add (Code.mul (.const .nat 2) (Code.add (Code.mul m i) j)) b

/-- The truth-setting ring element `(i, j)`, numbered `m * i + j`. -/
def ringIdxOf {σ : Ty} (m i j : Code σ .nat) : Code σ .nat :=
  Code.add (Code.mul m i) j

/-- The clause-testing element of clause `j`, numbered above every ring
element. -/
def testIdxOf {σ : Ty} (n m j : Code σ .nat) : Code σ .nat :=
  Code.add (Code.mul (Code.add n (.const .nat 1)) m) j

/-- The garbage-collection element `(j, i')`, numbered above every testing
element. -/
def junkIdxOf {σ : Ty} (n m j i : Code σ .nat) : Code σ .nat :=
  Code.add (Code.add (Code.mul (Code.add n (.const .nat 1)) m) m)
    (Code.add (Code.mul n j) i)

/-- The variable slot of a ring position `(i, j)`. -/
def ringI : Code (.pair EnvTy (.pair .nat .nat)) .nat := .comp .snd .fst

/-- The clause index of a ring position `(i, j)`. -/
def ringJ : Code (.pair EnvTy (.pair .nat .nat)) .nat := .comp .snd .snd

/-- The cyclic successor of the clause index — `Sat3dm.next` in closed form
(`next_val`): the ordinary successor, wrapping to zero at the end. This is the
shift that closes each truth-setting component into a ring. -/
def nextJ : Code (.pair EnvTy (.pair .nat .nat)) .nat :=
  .branch (.comp (.pair (Code.add ringJ (.const .nat 1)) envM) .natEq)
    (.const .nat 0) (Code.add ringJ (.const .nat 1))

/-- The "`i` is true" ring triple: it consumes the *negative* external
element. -/
def trueTripCode : Code (.pair EnvTy (.pair .nat .nat)) TripleTy :=
  .pair (extIdxOf envM ringI ringJ (.const .nat 0))
    (.pair (ringIdxOf envM ringI ringJ) (ringIdxOf envM ringI ringJ))

/-- The "`i` is false" ring triple: it consumes the positive external element
and takes the *next* ring element. -/
def falseTripCode : Code (.pair EnvTy (.pair .nat .nat)) TripleTy :=
  .pair (extIdxOf envM ringI ringJ (.const .nat 1))
    (.pair (ringIdxOf envM ringI ringJ) (ringIdxOf envM ringI nextJ))

/-- The ring positions `(i, j)`: every variable slot against every clause. -/
def ringPositions : Code SatTy (.list (.pair .nat .nat)) :=
  .comp (.pair (.comp slotsCode Code.indices) (.comp clauseUnits Code.indices)) Code.cross

/-- The "all true" halves of the truth-setting components. -/
def trueList : Code SatTy (.list TripleTy) :=
  .comp (.pair envCode ringPositions) (.listMapEnv trueTripCode)

/-- The "all false" halves of the truth-setting components. -/
def falseList : Code SatTy (.list TripleTy) :=
  .comp (.pair envCode ringPositions) (.listMapEnv falseTripCode)

/-- The satisfaction-testing triple of one literal `(v, pol)` of clause `j`:
it consumes the external element that the ring of `v`'s slot releases exactly
when the literal holds, together with the clause's private pair. -/
def litTripCode : Code (.pair (.pair EnvTy .nat) LitTy) TripleTy :=
  .pair
    (extIdxOf (.comp (.comp .fst .fst) .snd)
      (.comp (.pair (.comp (.comp .fst .fst) .fst) (.comp .snd .fst)) slotOfCode)
      (.comp .fst .snd)
      (.branch (.comp .snd .snd) (.const .nat 1) (.const .nat 0)))
    (.pair
      (testIdxOf (.comp (.comp (.comp .fst .fst) .fst) .listLen)
        (.comp (.comp .fst .fst) .snd) (.comp .fst .snd))
      (testIdxOf (.comp (.comp (.comp .fst .fst) .fst) .listLen)
        (.comp (.comp .fst .fst) .snd) (.comp .fst .snd)))

/-- The testing triples of one enumerated clause `(c, j)`. -/
def clauseTests : Code (.pair EnvTy (.pair ClauseTy .nat)) (.list TripleTy) :=
  .comp (.pair (.pair .fst (.comp .snd .snd)) (.comp .snd .fst))
    (.listMapEnv litTripCode)

/-- The satisfaction-testing component: one triple per literal occurrence. -/
def testList : Code SatTy (.list TripleTy) :=
  .comp (.pair envCode .listEnum) (.comp (.listMapEnv clauseTests) .listJoin)

/-- The garbage-collection triple joining the internal pair `(j, i')` to an
arbitrary external element `w`. -/
def junkTripCode : Code (.pair EnvTy (.pair (.pair .nat .nat) .nat)) TripleTy :=
  .pair (.comp .snd .snd)
    (.pair (junkIdxOf envN envM (.comp (.comp .snd .fst) .fst)
              (.comp (.comp .snd .fst) .snd))
      (junkIdxOf envN envM (.comp (.comp .snd .fst) .fst)
        (.comp (.comp .snd .fst) .snd)))

/-- The garbage-collection component: every internal pair against every
external element. -/
def junkList : Code SatTy (.list TripleTy) :=
  .comp
    (.pair envCode
      (.comp
        (.pair
          (.comp (.pair (.comp clauseUnits Code.indices) (.comp varsCode Code.indices))
            Code.cross)
          (.comp extElems Code.indices))
        Code.cross))
    (.listMapEnv junkTripCode)

/-- The available triples: the two halves of every truth-setting ring, the
testing triples of every literal occurrence, and the garbage-collection
triples. -/
def triplesCode : Code SatTy (.list TripleTy) :=
  .comp (.pair trueList
      (.comp (.pair falseList (.comp (.pair testList junkList) .listAppend)) .listAppend))
    .listAppend

end SatToMatching3DCode

open SatToMatching3DCode

/-- The SAT → 3-DIMENSIONAL MATCHING instance map as a program: the external
element list, the internal element list twice (the `X` and `Y` coordinates
share it), and the triples of the three components. -/
def satToMatching3DCode : Code SatTy Matching3DTy :=
  .pair extElems (.pair slotElems (.pair slotElems triplesCode))

end Cert
end Lax833301Proofs.PackingReductions
