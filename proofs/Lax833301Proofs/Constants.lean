import Lax833301.Constants
import Mathlib.Tactic

namespace Lax833301Proofs.Constants

/--
---
conclusion: Lax833301.Constants.depth
---
The Archimedean property gives the required integer.
-/
theorem depth (c : ℝ) (hc : 1 ≤ c) : ∃ D : ℕ, 0 < D ∧ 12*c < D := by
  obtain ⟨D,h⟩ := exists_nat_gt (12*c)
  exact ⟨D, by exact_mod_cast (show (0:ℝ) < D by linarith), h⟩

/--
---
conclusion: Lax833301.Constants.fiber
---
Take $n=D+A+300$, $t=16n$ and $\ell=4n$. Then $Dt^2+3<n^4\le2^{4n}$,
while $(2D+1)(12n)^2> D(16n)^2$.
-/
theorem fiber (D A : ℕ) (hD : 0 < D) : ∃ t l : ℕ,
    0 < t ∧ A ≤ t ∧ t^2 < 2^t ∧ D*t^2+3 < 2^t ∧ D*t^2+2 < 2^(l+1) ∧
    l < t ∧ D*t^2 < (2*D+1)*(t-l)^2 := by
  obtain ⟨n,hn,h₁,h₂⟩ : ∃ n : ℕ, 300 ≤ n ∧ D ≤ n ∧ A ≤ n :=
    ⟨D + A + 300, by omega, by omega, by omega⟩
  have h₃ : 0 < n^3 := by positivity
  have scaled := Nat.mul_le_mul_right (n^3) hn
  have cubed := Nat.mul_le_mul_right ((16*n)^2) h₁
  have hw : D*(16*n)^2 + 3 < n^4 := by nlinarith only [scaled, cubed, h₃]
  have hp : n^4 ≤ 2^(4*n) := by
    rw [Nat.mul_comm 4 n, pow_mul]
    exact Nat.pow_le_pow_left (Nat.le_of_lt (Nat.lt_two_pow_self)) 4
  have raw := hw.trans_le hp
  have ht : 4*n ≤ 16*n := by omega
  have full := raw.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) ht)
  have dpos : 1 ≤ D := hD
  have codes := Nat.mul_le_mul_right ((16*n)^2) dpos
  have step := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_succ (4*n))
  refine ⟨16*n, 4*n, by omega, by omega, ?_, full, by omega, by omega, ?_⟩
  · have codelower : (16*n)^2 ≤ D*(16*n)^2 := by simpa only [one_mul] using codes
    omega
  · have sub : 16*n-4*n=12*n := by omega
    rw [sub]
    have hn₂ : 0 < n^2 := by positivity
    nlinarith only [hn₂, Nat.zero_le (D*n^2)]

end Lax833301Proofs.Constants
