import Mathlib.Logic.Basic

/- Adapted from Dominik Peters, HardnessReductionsLean, revision 786ea48.
   
MIT License

Copyright (c) 2026 Dominik Peters

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
 -/

set_option autoImplicit true


namespace Lax833301Proofs.PackingReductions

universe u v w

/-- A decision problem over instances of type `α`: the set of yes-instances,
given as a predicate. -/
def Problem (α : Type u) : Type u := α → Prop

/-- A many-one reduction from `P` to `Q`: a map on instances that preserves and
reflects yes-instances. No resource bound is imposed here. -/
structure Reduction {α : Type u} {β : Type v} (P : Problem α) (Q : Problem β) where
  /-- The underlying map on instances. -/
  map : α → β
  /-- The map preserves and reflects yes-instances. -/
  correct : ∀ x, P x ↔ Q (map x)

@[inherit_doc] infixr:25 " ⟶ᵣ " => Reduction

namespace Reduction

variable {α : Type u} {β : Type v} {γ : Type w}
variable {P : Problem α} {Q : Problem β} {R : Problem γ}

/-- The identity reduction. -/
def id (P : Problem α) : P ⟶ᵣ P := ⟨fun x ↦ x, fun _ ↦ Iff.rfl⟩

/-- Composition of reductions. -/
def comp (r : P ⟶ᵣ Q) (s : Q ⟶ᵣ R) : P ⟶ᵣ R :=
  ⟨fun x ↦ s.map (r.map x), fun x ↦ (r.correct x).trans (s.correct _)⟩

@[simp] theorem comp_map (r : P ⟶ᵣ Q) (s : Q ⟶ᵣ R) (x : α) :
    (r.comp s).map x = s.map (r.map x) := rfl

end Reduction

/-- Pull back a problem along an interpretation map: `P.comap f` is the
problem on `β`-instances whose meaning is given by transporting to `α` via
`f`. Used to define concrete (encoded) versions of abstract problems. -/
def Problem.comap {α : Type u} {β : Type v} (P : Problem α) (f : β → α) : Problem β :=
  fun b ↦ P (f b)

/-- Restrict a problem to instances satisfying a side condition, in the
promise-free formulation: a yes-instance of `P.restrict R` is an instance
that satisfies `R` *and* is a yes-instance of `P`; an instance violating `R`
is simply a no-instance. No promise infects the instance type, so reductions
between restricted problems remain plain `Reduction`s.

"`P` is hard even if `R`" (Garey–Johnson's "remains NP-complete even if …")
is then a first-class statement: a reduction *into* `P.restrict R`. -/
def Problem.restrict {α : Type u} (P : Problem α) (R : α → Prop) : Problem α :=
  fun x ↦ R x ∧ P x

namespace Reduction

variable {α : Type u} {β : Type v} {P : Problem α} {Q : Problem β}

/-- Strengthen a reduction into a restriction of its target: if the map lands
in `R` on every input, then `P` reduces to `Q` even restricted to `R`. This is
the usual situation for gadget constructions, whose outputs satisfy the
restriction by construction. -/
def codRestrict (r : P ⟶ᵣ Q) (R : β → Prop) (h : ∀ x, R (r.map x)) :
    P ⟶ᵣ Q.restrict R :=
  ⟨r.map, fun x ↦
    ⟨fun hp ↦ ⟨h x, (r.correct x).mp hp⟩, fun hq ↦ (r.correct x).mpr hq.2⟩⟩

/-- Weakening: a restricted problem reduces to the unrestricted one — hardness
even-if implies plain hardness. Not by the identity map! `R x ∧ Q x ↔ Q x`
fails for yes-instances of `Q` violating `R`; the correct map keeps instances
satisfying `R` and sends the rest to a fixed no-instance. This requires the
restriction to be decidable — the classical requirement that promises be
checkable, falling out of the formalization by itself. -/
def ofRestrict {Q : Problem α} (R : α → Prop) [DecidablePred R]
    (no : α) (hno : ¬Q no) : Q.restrict R ⟶ᵣ Q where
  map x := if R x then x else no
  correct x := by
    by_cases h : R x
    · rw [if_pos h]
      exact ⟨fun hq ↦ hq.2, fun hq ↦ ⟨h, hq⟩⟩
    · rw [if_neg h]
      exact ⟨fun hq ↦ absurd hq.1 h, fun hq ↦ absurd hq hno⟩

end Reduction

/-- `P ≤ᵣ Q`: there exists a many-one reduction from `P` to `Q`. -/
def Reducible {α : Type u} {β : Type v} (P : Problem α) (Q : Problem β) : Prop :=
  Nonempty (P ⟶ᵣ Q)

@[inherit_doc] infix:50 " ≤ᵣ " => Reducible

theorem Reducible.trans {α : Type u} {β : Type v} {γ : Type w}
    {P : Problem α} {Q : Problem β} {R : Problem γ}
    (h₁ : P ≤ᵣ Q) (h₂ : Q ≤ᵣ R) : P ≤ᵣ R :=
  h₁.elim fun r ↦ h₂.elim fun s ↦ ⟨r.comp s⟩

end Lax833301Proofs.PackingReductions
