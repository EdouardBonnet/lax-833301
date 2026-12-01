import Lax833301.Expansion

/-!
---
title: Load amplification
type: lemma
---
If every order of a template fails some probe, every depth-$d$ expansion
has a coordinate of load at least $d+1$. Copies may interleave arbitrarily.
-/

namespace Lax833301.Amplification

open Schedules Expansion

axiom peak (T : Template)
    (fails : ∀ time, T.Respects time → ¬ T.Succeeds time) (d : ℕ)
    (f : Clock T d) (h : Legal T d f) :
  ∃ z q, f (terminal T d false) ≤ z ∧ z ≤ f (terminal T d true) ∧
    d + 1 ≤ load T d f z q

end Lax833301.Amplification
