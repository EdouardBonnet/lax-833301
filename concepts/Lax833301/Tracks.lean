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

abbrev Edges := List (Label × Label)

def chain (xs : List Label) : Edges := xs.zip xs.tail

def itemArcs (I : Instance) (i : Fin (items I)) : Edges :=
  let bits := (List.range (nameLength I)).map (Label.bit i)
  let letters := (List.range (2*I.size i)).map (Label.letter i)
  [(Label.gate, .item i false), (.item i true, .collector), (.item i false, .item i true)] ++
    chain ([.item i false] ++ bits ++ letters ++ [.item i true])

def stageArcs (I : Instance) (u : ℕ) : Edges :=
  let h := nameLength I
  let parity := (u % h + 1) % 2
  let replacements := (List.range 4).flatMap fun r =>
    let newOpen := Label.name (u+1) r false
    let oldClose := Label.name u r true
    let other := if r/2 = parity then r ^^^ 1 else r
    [(Label.stage u false, newOpen), (.stage u false, oldClose),
     (newOpen, .stage u true), (oldClose, .stage u true),
     (newOpen, .name u other true)]
  let nextStage := if (u+1) % h = 0 then
    [(.stage u true, .boundary ((u+1)/h))] ++
      (if u+1 < stages I then [(.boundary ((u+1)/h), .stage (u+1) false)] else [])
    else [(.stage u true, .stage (u+1) false)]
  replacements ++ nextStage

def arcs (I : Instance) : Edges :=
  let m := I.m
  let b := I.b
  let n := slots I
  let last := stages I
  let frame : Edges := [(.boundary 0, .gate), (.collector, .boundary (items I)),
    (.boundary 0,.stage 0 false), (.entry,.slot 0 false), (.slot 0 false,.boundary 0),
    (.boundary (items I), .slot (n-1) true), (.slot (n-1) true, .exit)]
  let nameEnds := (List.range 4).flatMap fun r =>
    [(Label.entry, .name 0 r false), (.name 0 r false,.boundary 0),
     (.boundary (items I), .name last r true), (.name last r true,.exit)]
  let nameIntervals := (List.range (last+1)).flatMap fun u =>
    (List.range 4).map fun r => (Label.name u r false, Label.name u r true)
  let sizeTrack := [Label.slot 0 false] ++ ((List.range (n-1)).flatMap fun v =>
    [Label.slot (v+1) false, .slot v true]) ++ [.slot (n-1) true]
  let binArcs := (List.range (m-1)).flatMap fun j =>
    let k := 2*(j+1)*b
    [(Label.slot k false,.boundary (3*(j+1))), (.boundary (3*(j+1)),.slot (k-1) true)]
  frame ++ nameEnds ++ nameIntervals ++ (List.finRange (items I)).flatMap (itemArcs I) ++
    (List.range last).flatMap (stageArcs I) ++ chain sizeTrack ++
    (List.range n).map (fun v => (Label.slot v false, Label.slot v true)) ++ binArcs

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
  arc u v := (Sum.elim fixedLabel probeLabel u, Sum.elim fixedLabel probeLabel v) ∈ arcs I

end Lax833301.Tracks
