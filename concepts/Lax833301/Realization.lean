import Lax833301.Expansion
import Mathlib.Combinatorics.SimpleGraph.Basic

/-!
---
title: The graph of an expanded schedule
type: definition
---
An event has $t$ fibers indexed by $t$-bit words. Arcs read one bit of the
successor. Each interval has $t^2$ marker groups and a private auxiliary
event. A marker sees its opening through a fixed bit, its auxiliary event
through a group code, and its designated coordinate vertices through its
own word. All edges are given by these rules.
-/

namespace Lax833301.Realization

open Schedules Expansion

abbrev Bits (t : ℕ) := Fin t → Bool
abbrev Group (t : ℕ) := Fin t × Fin t
abbrev Node (T : Template) (d : ℕ) := Event T d ⊕ Interval T d
abbrev Vertex (T : Template) (d t : ℕ) :=
  (Node T d × Fin t × Bits t) ⊕ (Coord d × Fin t) ⊕ (Interval T d × Group t × Bits t)

def nodeArc {T : Template} {d : ℕ} : Node T d → Node T d → Prop
  | .inl u, .inl v => arc T d u v
  | .inl u, .inr i => u = endpoint T d i true
  | _, _ => False

def code {t : ℕ} (k : Group t) (j : Fin t) : Bool :=
  (k.1.val * t + k.2.val + 1).testBit j.val

def edge {T : Template} {d t : ℕ} : Vertex T d t → Vertex T d t → Prop
  | .inl (u,j,_), .inl (v,_,x) => nodeArc u v ∧ x j = true
  | .inr (.inr (i,k,_)), .inl (.inl v,_,y) => v = endpoint T d i false ∧ y k.1 = true
  | .inr (.inr (i,k,_)), .inl (.inr i',j,_) => i = i' ∧ code k j = true
  | .inr (.inr (i,_,x)), .inr (.inl (q,j)) => uses T d i q ∧ x j = true
  | _, _ => False

def graph (T : Template) (d t : ℕ) : SimpleGraph (Vertex T d t) :=
  SimpleGraph.fromRel edge

end Lax833301.Realization
