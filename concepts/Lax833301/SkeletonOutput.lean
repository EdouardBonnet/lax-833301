import Lax833301.PathBags
import Lax833301.Tracks
import Mathlib.Combinatorics.SimpleGraph.Maps

/-!
---
title: Writing the expanded skeleton and its bag lift
type: lemma
---
For fixed $d,t$, recursively substitute the probe gadgets, number the graph
vertices, and write the adjacency and bag incidence matrices. The underlying
skeleton bags have size bounded in terms of $d$. The transducer writes
these same matrices on every unary input, independently of its answer.
-/

namespace Lax833301.SkeletonOutput

open Schedules Expansion Realization ThreePartition Tracks Instances PathBags
open Lax183560.PathDecomposition Lax434930.PolynomialTime

noncomputable def preimageBag {V : Type} {n : ℕ} (e : Fin n ≃ V) (S : Finset V) : Finset (Fin n) := by
  classical exact Finset.univ.filter (fun v => e v ∈ S)

/-- The same bounded-width layout works on positive and negative instances.
For fixed depth its number of bags is polynomial in the input length. -/
axiom bounded_bags (d : ℕ) :
  ∃ h k : ℕ, ∀ I : Instance, ∃ D : PathDecomposition (skeleton (template I) d),
    (∀ j, (D.bag j).card ≤ h) ∧ D.length ≤ (20 * (I.bits.length + 10))^k

axiom encode_graph (d t : ℕ) (hd : 0 < d) (ht : 0 < t) :
  ∃ h : ℕ, ∃ F : Word → Word, Poly F ∧ ∀ I : Instance,
    ∃ D : PathDecomposition (skeleton (template I) d), (∀ j, (D.bag j).card ≤ h) ∧
    ∃ n : ℕ, ∃ e : Fin n ≃ Vertex (template I) d t,
      F I.bits = encode ((graph (template I) d t).comap e) D.length
        (fun j => preimageBag e (bag (D.bag j)))

end Lax833301.SkeletonOutput
