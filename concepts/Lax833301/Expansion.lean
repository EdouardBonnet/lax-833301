import Lax833301.Schedules

/-!
---
title: Recursive replacement of probes
type: definition
---
At depth $0$ the replacement is a single interval. At depth $d+1$ the events
are the fixed events of the template and the events in a depth-$d$ copy for
each probe. An external arc leaves a child's exit or arrives at its entry.
A coordinate has one type per level. Its load is the number of active
intervals whose prefix matches that coordinate.
-/

namespace Lax833301.Expansion

open Schedules

def Event (T : Template) : ℕ → Type
  | 0 => Bool
  | d+1 => T.Fixed ⊕ (T.Probe × Event T d)

def Interval (T : Template) : ℕ → Type
  | 0 => Unit
  | d+1 => T.Blocker ⊕ (T.Probe × Interval T d)

def Coord : ℕ → Type
  | 0 => Unit
  | d+1 => Kind × Coord d

noncomputable instance eventFinite (T : Template) (d : ℕ) : Fintype (Event T d) := by
  induction d with
  | zero => exact inferInstanceAs (Fintype Bool)
  | succ d ih => exact inferInstanceAs (Fintype (T.Fixed ⊕ (T.Probe × Event T d)))

noncomputable instance intervalFinite (T : Template) (d : ℕ) : Fintype (Interval T d) := by
  induction d with
  | zero => exact inferInstanceAs (Fintype Unit)
  | succ d ih => exact inferInstanceAs (Fintype (T.Blocker ⊕ (T.Probe × Interval T d)))

instance coordFinite (d : ℕ) : Fintype (Coord d) := by
  induction d with
  | zero => exact inferInstanceAs (Fintype Unit)
  | succ d ih => exact inferInstanceAs (Fintype (Kind × Coord d))

def terminal (T : Template) : (d : ℕ) → Bool → Event T d
  | 0, endPoint => endPoint
  | _+1, endPoint => Sum.inl (if endPoint then T.exit else T.entry)

def endpoint (T : Template) : (d : ℕ) → Interval T d → Bool → Event T d
  | 0, _, e => e
  | _+1, .inl i, e => Sum.inl (if e then T.closing i else T.opening i)
  | d+1, .inr (p,i), e => Sum.inr (p, endpoint T d i e)

def uses (T : Template) : (d : ℕ) → Interval T d → Coord d → Prop
  | 0, _, _ => True
  | _+1, .inl i, (r,_) => T.color i = r
  | d+1, .inr (p,i), (r,q) => T.test p = r ∧ uses T d i q

def port (T : Template) (d : ℕ) (e : T.Event) (last : Bool) : Event T (d+1) :=
  match e with
  | .inl v => Sum.inl v
  | .inr p => Sum.inr (p, terminal T d last)

def arc (T : Template) : (d : ℕ) → Event T d → Event T d → Prop
  | 0, a, b => a = false ∧ b = true
  | d+1, a, b =>
    (∃ u v, T.arc u v ∧ a = port T d u true ∧ b = port T d v false) ∨
    ∃ p x y, arc T d x y ∧ a = Sum.inr (p,x) ∧ b = Sum.inr (p,y)

abbrev Clock (T : Template) (d : ℕ) := Event T d → ℕ

def child {T : Template} {d : ℕ} (f : Clock T (d+1)) (p : T.Probe) : Clock T d :=
  fun x => f (Sum.inr (p,x))

/-- Respect the local arcs and keep every copy between its entry and exit. -/
def Legal (T : Template) : (d : ℕ) → Clock T d → Prop
  | 0, f => f false < f true
  | d+1, f =>
    (∀ p, Legal T d (child f p)) ∧
    (∀ u v, T.arc u v → f (port T d u true) < f (port T d v false)) ∧
    ∀ x, f (terminal T (d+1) false) ≤ f x ∧ f x ≤ f (terminal T (d+1) true)

noncomputable def load (T : Template) : (d : ℕ) → Clock T d → ℕ → Coord d → ℕ
  | 0, f, z, _ => if f false ≤ z ∧ z < f true then 1 else 0
  | d+1, f, z, (r,q) =>
    T.count (fun v => f (Sum.inl v)) z (fun i => T.color i = r) +
    ∑ p : T.Probe, if T.test p = r then load T d (child f p) z q else 0

end Lax833301.Expansion
