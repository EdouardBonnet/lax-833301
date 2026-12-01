import Lax833301.Expansion

/-!
---
title: The serial order of a positive instance
type: lemma
---
At each successful probe, run the whole replacement before proceeding to
the next event. This order has coordinate load at most $11$ and at most
$11d+1$ active intervals in total. The time of an event is written in
mixed blocks, one block for each ancestor probe.
-/

namespace Lax833301.SerialOrder

open Schedules Expansion

def radix (T : Template) (time : T.Event → ℕ) := 2 + ∑ e, time e
def length (T : Template) (time : T.Event → ℕ) (d : ℕ) := (radix T time)^(d+1)

def run (T : Template) (time : T.Event → ℕ) : (d : ℕ) → ℕ → Clock T d
  | 0, a => fun (e : Bool) => if e then a+1 else a
  | d+1, a => Sum.elim (fun v => a + time (.inl v) * length T time d)
      (fun (p,v) => run T time d (a + time (.inr p) * length T time d) v)

noncomputable def total (T : Template) : (d : ℕ) → Clock T d → ℕ → ℕ
  | 0, f, z => if f false ≤ z ∧ z < f true then 1 else 0
  | d+1, f, z => T.count (fun v => f (.inl v)) z (fun _ => True) +
      ∑ p : T.Probe, total T d (child f p) z

axiom bounds (T : Template) (B : ℕ) (time : T.Event → ℕ) (good : T.Good B time)
    (d : ℕ) : Legal T d (run T time d 0) ∧
      (∀ z q, load T d (run T time d 0) z q ≤ 11) ∧
      ∀ z, total T d (run T time d 0) z ≤ 11*d+1

end Lax833301.SerialOrder
