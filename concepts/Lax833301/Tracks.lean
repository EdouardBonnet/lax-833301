import Lax833301.Schedules
import Lax833301.ThreePartition
import Mathlib.Data.Nat.Log

/-!
---
title: The item, name, and size tracks
type: definition
---
Each item has a lock interval, a binary name of common length, and the size
word $(ab)^{a_i}$. Boundary probes delimit $3m$ windows. The name track can
offer one bit per stage. The size track offers $2mb$ alternating slots, with
every third window boundary in the overlap between consecutive bins.
-/

namespace Lax833301.Tracks

open Schedules ThreePartition

abbrev items (I : Instance) := 3*I.m
def nameLength (I : Instance) := Nat.clog 2 (items I)
abbrev stages (I : Instance) := items I * nameLength I
abbrev slots (I : Instance) := 2*I.m*I.b

abbrev Blocker (I : Instance) := Fin (items I) ⊕ (Fin (stages I + 1) × Fin 4) ⊕ Fin (slots I)
abbrev Fixed (I : Instance) := Fin 4 ⊕ (Fin (stages I) × Bool) ⊕ (Blocker I × Bool)
abbrev Probe (I : Instance) := Fin (items I + 1) ⊕ (Fin (items I) × Fin (nameLength I)) ⊕
  (Σ i : Fin (items I), Fin (2*I.size i))

/-- Natural-number labels used to specify consecutive pairs on the tracks. -/
inductive Label where
  | entry | exit | gate | collector
  | stage (u : ℕ) (endOfStage : Bool)
  | item (i : ℕ) (close : Bool)
  | name (u r : ℕ) (close : Bool)
  | slot (v : ℕ) (close : Bool)
  | boundary (j : ℕ)
  | bit (i u : ℕ)
  | letter (i v : ℕ)
  deriving DecidableEq

def endpoint {I : Instance} (b : Blocker I) (close : Bool) : Label :=
  match b with
  | .inl i => .item i close
  | .inr (.inl (u,r)) => .name u r close
  | .inr (.inr v) => .slot v close

def fixedLabel {I : Instance} : Fixed I → Label
  | .inl j => match j.val with
    | 0 => .entry | 1 => .exit | 2 => .gate | _ => .collector
  | .inr (.inl (u,e)) => .stage u e
  | .inr (.inr (b,c)) => endpoint b c

def probeLabel {I : Instance} : Probe I → Label
  | .inl j => .boundary j
  | .inr (.inl (i,u)) => .bit i u
  | .inr (.inr ⟨i,v⟩) => .letter i v

def nameKind (r : Fin 4) : Kind := ⟨3+r.val, by omega⟩

def color {I : Instance} : Blocker I → Kind
  | .inl _ => 2
  | .inr (.inl (_,r)) => nameKind r
  | .inr (.inr v) => if v.val % 2 = 0 then 1 else 0

def test {I : Instance} : Probe I → Kind
  | .inl _ => 2
  | .inr (.inl (i,u)) =>
    let bit := (i.val.testBit u.val).toNat
    nameKind ⟨2*((u.val+1)%2)+bit, by cases h : i.val.testBit u.val <;> simp [bit,h] <;> omega⟩
  | .inr (.inr ⟨_,v⟩) => if v.val % 2 = 0 then 0 else 1

def itemSize (I : Instance) (i : ℕ) : ℕ :=
  if h : i < items I then I.size ⟨i,h⟩ else 0

/-- The first size blocker of the next bin opens before the common boundary;
the last size blocker of the preceding bin closes after it. -/
def binBoundary (I : Instance) (j k : ℕ) : Prop :=
  0 < j ∧ j < items I ∧ j % 3 = 0 ∧ k = 2*(j/3)*I.b

def crossed (I : Instance) (u r : ℕ) : ℕ :=
  if r/2 = (u % nameLength I + 1) % 2 then r ^^^ 1 else r

/-- Consecutive track events and the additional precedence arcs, tested on
labels of actual events. Indices in labels start at zero. -/
def precedes (I : Instance) : Label → Label → Prop
  | .entry, .slot v false => v = 0
  | .entry, .name u _ false => u = 0
  | .gate, .item _ false => True
  | .item _ true, .collector => True
  | .collector, .boundary j => j = items I
  | .boundary j, .gate => j = 0
  | .item i false, .item k true => i = k
  | .item i false, .bit k u => i = k ∧ u = 0
  | .bit i u, .bit k v => i = k ∧ v = u+1
  | .bit i u, .letter k v => i = k ∧ u+1 = nameLength I ∧ v = 0
  | .letter i v, .letter k w => i = k ∧ w = v+1
  | .letter i v, .item k true => i = k ∧ v+1 = 2*itemSize I i
  | .name u _ false, .boundary j => u = 0 ∧ j = 0
  | .boundary j, .name u _ true => j = items I ∧ u = stages I
  | .name u _ true, .exit => u = stages I
  | .name u r false, .name v s true =>
    (u = v ∧ r = s) ∨ (u = v+1 ∧ s = crossed I v r)
  | .stage u false, .name v _ c => v = if c then u else u+1
  | .name v _ c, .stage u true => v = if c then u else u+1
  | .stage u true, .stage v false => v = u+1 ∧ v % nameLength I ≠ 0
  | .boundary j, .stage u false => u = j * nameLength I
  | .stage u true, .boundary j => u+1 = j * nameLength I
  | .slot v false, .boundary j => (v = 0 ∧ j = 0) ∨ binBoundary I j v
  | .boundary j, .slot v true =>
    (j = items I ∧ v+1 = slots I) ∨ binBoundary I j (v+1)
  | .slot v true, .exit => v+1 = slots I
  | .slot v false, .slot w false => v = 0 ∧ w = 1
  | .slot v false, .slot w true => v = w ∨ v = w+1
  | .slot v true, .slot w false => w = v+2
  | .slot v true, .slot w true => w = v+1 ∧ w+1 = slots I
  | _, _ => False

noncomputable def template (I : Instance) : Template where
  Fixed := Fixed I
  Probe := Probe I
  Blocker := Blocker I
  entry := .inl 0
  exit := .inl 1
  collector := .inl 3
  opening b := .inr (.inr (b,false))
  closing b := .inr (.inr (b,true))
  color := color
  test := test
  arc u v := precedes I (Sum.elim fixedLabel probeLabel u) (Sum.elim fixedLabel probeLabel v)

end Lax833301.Tracks
