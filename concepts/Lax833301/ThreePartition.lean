import Lax833301.Instances
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
---
title: Unary 3-Partition
type: theorem
---
There are $3m$ positive item sizes, each strictly between $b/4$ and $b/2$,
of total size $mb$. A solution assigns 3 items of total size $b$ to each bin.
This restriction of 3-Partition, with all numbers written in unary, is
NP-hard (Garey and Johnson, problem SP15).
-/

namespace Lax833301.ThreePartition

open Lax434930.PolynomialTime Lax434930.NondeterministicPolynomialTime
open Lax429075.Encoding Instances

structure Instance where
  m : ℕ
  b : ℕ
  nonempty : 0 < m
  size : Fin (3*m) → ℕ
  small : ∀ i, 2 * size i < b
  large : ∀ i, b < 4 * size i
  total : ∑ i, size i = m * b

def Instance.bits (I : Instance) : Word :=
  encodeNat I.m ++ encodeNat I.b ++ (List.ofFn (fun i => encodeNat (I.size i))).flatten

def Instance.Positive (I : Instance) : Prop :=
  ∃ bin : Fin (3*I.m) → Fin I.m, ∀ j,
    (Finset.univ.filter fun i => bin i = j).card = 3 ∧
    (∑ i ∈ Finset.univ.filter (fun i => bin i = j), I.size i) = I.b

axiom hardness (A : Language) (hA : A ∈ NP) :
  ∃ f : Word → Word, Poly f ∧ ∀ x, ∃ I : Instance,
    f x = I.bits ∧ (x ∈ A ↔ I.Positive)

end Lax833301.ThreePartition
