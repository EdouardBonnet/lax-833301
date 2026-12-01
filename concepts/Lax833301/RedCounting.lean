import Lax833301.Realization
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi

/-!
---
title: Counting red neighbors by binary projections
type: lemma
---
A fiber that meets $m$ parts pins at most $\lfloor\log_2 m\rfloor$ bits:
the restrictions of its words to the pinned positions distinguish parts.
For $b$ active intervals using one coordinate, count incidences between
marker groups and the $t$ designated vertices. Distinct groups witness
distinct neighbors, even when some designated vertices belong to the same
part.
-/

namespace Lax833301.RedCounting

open Realization

noncomputable def classes {t : ℕ} {P : Type} (part : Bits t → P) : Finset P := by
  classical exact Finset.univ.image part

def Mixed {t : ℕ} {P : Type} (part : Bits t → P) (j : Fin t) : Prop :=
  ∃ x y, part x = part y ∧ x j ≠ y j

noncomputable def pinned {t : ℕ} {P : Type} (part : Bits t → P) : Finset (Fin t) := by
  classical exact Finset.univ.filter fun j => ¬ Mixed part j

axiom projection {t : ℕ} {P : Type} (part : Bits t → P) :
  2 ^ (pinned part).card ≤
    (classes part).card

abbrev Marker (b t : ℕ) := Fin b × Fin t × Fin t

structure Observation (b t w : ℕ) where
  Part : Type
  opening : Fin b → Bits t → Part
  marker : Marker b t → Bits t → Part
  red : Fin t → Finset Part
  openingSmall : ∀ a, (classes (opening a)).card ≤ w+2
  groupSmall : ∀ a i k, Mixed (opening a) i → (classes (marker (a,i,k))).card ≤ w+2
  apart : ∀ a b x y, marker a x = marker b y → a = b
  witnesses : ∀ a j x y, marker a x = marker a y → x j ≠ y j → marker a x ∈ red j
  degree : ∀ j, (red j).card ≤ w

axiom bound {b t w l : ℕ} (O : Observation b t w) (ht : 0 < t) (hl : w+2 < 2^(l+1)) :
  b * (t-l)^2 ≤ w

end Lax833301.RedCounting
