import Mathlib.Combinatorics.SimpleGraph.Maps
import Lax833301.Realization
import Lax833301.Tracks

/-!
---
title: Polynomial construction with a supplied decomposition
type: lemma
---
At fixed depth $d$ and fiber index size $t$, a polynomial-time transducer
writes the graph of the expanded instance and a path decomposition whose
width depends only on $d,t$. The same construction works on both sides of
unary 3-Partition.
-/

namespace Lax833301.GraphOutput

open Schedules ThreePartition Tracks Instances Lax434930.PolynomialTime

def Represents (I : Instance) (d t : ℕ) (J : Input) : Prop :=
  Nonempty (J.graph ≃g Realization.graph (template I) d t)

axiom write (d t : ℕ) (hd : 0 < d) (ht : 0 < t) :
  ∃ p : ℕ, ∃ F : Word → Word, Poly F ∧ ∀ I : Instance, ∃ J : Input,
    F I.bits = J.bits ∧ J.Bounded p ∧ Represents I d t J

end Lax833301.GraphOutput
