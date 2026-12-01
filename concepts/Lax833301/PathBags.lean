import Lax833301.Realization
import Lax183560.PathDecomposition
import Mathlib.Data.Fintype.Pi

/-!
---
title: Lifting the bags of the expanded skeleton
type: lemma
---
Replace each event in a skeleton bag by its event vertices. Include all the
coordinate vertices and, for each interval with an endpoint in the bag, its
auxiliary event and marker groups. The two endpoints share a bag, so their
bag intervals have a connected union. Distinct intervals have distinct
endpoints, which bounds the number of interval gadgets in each bag.
-/

namespace Lax833301.PathBags

open Schedules Expansion Realization Lax183560.PathDecomposition

def skeleton (T : Template) (d : ℕ) := SimpleGraph.fromRel fun u v =>
  arc T d u v ∨ ∃ i, u = endpoint T d i false ∧ v = endpoint T d i true

def near {T : Template} {d : ℕ} (S : Finset (Event T d)) (i : Interval T d) : Prop :=
  endpoint T d i false ∈ S ∨ endpoint T d i true ∈ S

def occurs {T : Template} {d t : ℕ} (S : Finset (Event T d)) : Vertex T d t → Prop
  | .inl (.inl v,_,_) => v ∈ S
  | .inl (.inr i,_,_) => near S i
  | .inr (.inl _) => True
  | .inr (.inr (i,_,_)) => near S i

noncomputable def bag {T : Template} {d t : ℕ} (S : Finset (Event T d)) :
    Finset (Vertex T d t) := by classical exact Finset.univ.filter (occurs S)

/-- A bound for a bag expanded from $h$ skeleton vertices. -/
def sizeBound (d t h : ℕ) := 7^d*t + h*(2*t+t^2)*2^t

axiom lift {T : Template} {d t : ℕ} (D : PathDecomposition (skeleton T d))
    (meet : ∀ i, ∃ j, endpoint T d i false ∈ D.bag j ∧ endpoint T d i true ∈ D.bag j) :
  ∃ P : PathDecomposition (graph T d t),
    ∃ e : Fin D.length ≃o Fin P.length, ∀ j, P.bag (e j) = bag (D.bag j)

axiom size {T : Template} {d t : ℕ} (S : Finset (Event T d))
    (separate : Function.Injective (fun p : Interval T d × Bool => endpoint T d p.1 p.2)) :
  (bag (t := t) S).card ≤ sizeBound d t S.card

end Lax833301.PathBags
