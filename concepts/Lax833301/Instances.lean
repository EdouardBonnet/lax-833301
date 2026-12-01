import Lax183560.PathDecomposition
import Lax228581.TwinWidth
import Lax429075.Encoding
import Lax434930.NondeterministicPolynomialTime
import Mathlib.Data.Real.Basic

/-!
---
title: Graphs supplied with a path decomposition
type: definition
---
The input contains the adjacency matrix of a numbered simple graph and the
incidence matrix of the bags of a path decomposition. Every output of a
promise reduction includes the decomposition. The parameter $p$ bounds each
bag size by $p+1$.
-/

namespace Lax833301.Instances

open Lax183560.PathDecomposition Lax434930.PolynomialTime
open Lax434930.NondeterministicPolynomialTime

abbrev Poly (f : Word → Word) := Nonempty (Turing.TM2ComputableInPolyTime id id f)

structure Input where
  n : ℕ
  graph : SimpleGraph (Fin n)
  path : PathDecomposition graph

def Input.Bounded (J : Input) (p : ℕ) : Prop := ∀ i, (J.path.bag i).card ≤ p + 1

noncomputable def encode {n : ℕ} (G : SimpleGraph (Fin n)) (m : ℕ)
    (bags : Fin m → Finset (Fin n)) : Word := by
  classical
  exact Lax429075.Encoding.encodeNat n ++
    (List.ofFn fun i => List.ofFn fun j => decide (G.Adj i j)).flatten ++
    Lax429075.Encoding.encodeNat m ++
    (List.ofFn fun i => List.ofFn fun v : Fin n => decide (v ∈ bags i)).flatten

noncomputable def Input.bits (J : Input) : Word := encode J.graph J.path.length J.path.bag

def GapHard (c : ℝ) (k p : ℕ) : Prop :=
  ∀ A : Language, A ∈ NP → ∃ f : Word → Word, Poly f ∧
    ∀ x, ∃ J : Input, f x = J.bits ∧ J.Bounded p ∧
      (x ∈ A → Lax228581.TwinWidth.twinWidth J.graph ≤ k) ∧
      (x ∉ A → c * k < (Lax228581.TwinWidth.twinWidth J.graph : ℝ))

end Lax833301.Instances
