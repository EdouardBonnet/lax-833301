import Lax833301Proofs.SweepOrder

namespace Lax833301Proofs.SweepCounts

open Lax833301.Schedules Lax833301.Expansion Lax833301.Realization Lax833301.SerialOrder
open SerialWindows SweepOrder CutSequence
open Compression (fiber mark anchor)

variable {T : Template} {d t : ℕ} (O : OrderData T d)

def CutCover (B : ℕ) := ∀ z, ∃ L R : Finset (Event T d),
  L.card ≤ 2+d*B ∧ R.card ≤ 2*d ∧
    ∀ u v, O.time u ≤ z → z < O.time v → arc T d u v → u ∈ L ∨ v ∈ R

private theorem node_cover {B : ℕ} (cov : CutCover O B) (z : ℕ) :
    ∃ L R : Finset (Node T d), L.card ≤ 2+d*B ∧ R.card ≤ 2*d+2 ∧
      ∀ u, nodeHour O u ≤ z → u ∈ L ∨ row O z u ⊆ R := by
  classical
  obtain ⟨P,Q,sp,sq,hit⟩ := cov z
  let E := Finset.univ.filter fun e => O.time e = z
  let I := Finset.univ.filter fun i => O.finish i = z
  have nE : E.card ≤ 1 := Finset.card_le_one.mpr fun _ more _ less => O.injective
    ((Finset.mem_filter.mp more).2.trans (Finset.mem_filter.mp less).2.symm)
  have nI : I.card ≤ 1 := Finset.card_le_one.mpr fun _ more _ less => finish_inj O
    ((Finset.mem_filter.mp more).2.trans (Finset.mem_filter.mp less).2.symm)
  let L := P.image (Sum.inl : Event T d → Node T d)
  let R := (Q ∪ E).image (Sum.inl : Event T d → Node T d) ∪ I.image Sum.inr
  refine ⟨L,R,Finset.card_image_le.trans sp,?_,?_⟩
  · have h₁ := Finset.card_union_le Q E
    have h₂ := Finset.card_image_le (s := Q ∪ E) (f := (Sum.inl : Event T d → Node T d))
    have h₃ := Finset.card_image_le (s := I) (f := (Sum.inr : Interval T d → Node T d))
    exact (Finset.card_union_le _ _).trans (by omega)
  · intro u hu
    by_cases mem : u ∈ L
    · exact .inl mem
    right
    intro v hv
    obtain ⟨edge,late⟩ := (mem_row O).mp hv
    rcases u with a|i <;> rcases v with b|j
    · change O.time a ≤ z at hu; change z ≤ O.time b at late
      apply Finset.mem_union_left
      apply Finset.mem_image_of_mem
      rcases late.eq_or_lt with eq|lt
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,eq.symm⟩)
      · rcases hit a b hu lt edge with left|right
        · exact False.elim (mem (Finset.mem_image_of_mem _ left))
        · exact Finset.mem_union_left _ right
    · obtain rfl : a = endpoint T d j true := edge
      exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,Nat.le_antisymm hu late⟩))
    · exact False.elim edge
    · exact False.elim edge

noncomputable def allowance (d B : ℕ) :=
  Fintype.card (Coord d) + ((2+d*B)+2^(2*d+2)) * (11*d+2) + 2

def Basic (c : ℕ) : Label T d t → Prop
  | .fixed _ | .ordinary _ _ _ | .group none => True
  | .fresh v => stamp O v = c+1
  | .group (some _) => False

theorem basic_bound {B : ℕ} (cov : CutCover O B) (tot : ∀ z, total T d O.time z ≤ 11*d+1)
    (ht : 0 < t) (c : ℕ) : ∃ D : Finset (Label T d t), D.card ≤ allowance d B*t ∧
      ∀ v, Basic O c (key O c v) → key O c v ∈ D := by
  classical
  let z := hour T d t c
  obtain ⟨L,R,lcap,rcap,hit⟩ := node_cover O cov z
  let rows := L.image (row O z) ∪ R.powerset
  let pins := insert none ((living O z).image some)
  let anchors := (Finset.univ : Finset (Coord d × Fin t)).image (Label.fixed (T := T))
  let tags := ((Finset.univ : Finset (Fin t)) ×ˢ (rows ×ˢ pins)).image
    (fun p : Fin t × Finset (Node T d) × Option (Interval T d) => Label.ordinary p.1 p.2.1 p.2.2)
  let changed := Finset.univ.filter fun v : Vertex T d t => stamp O v = c+1
  let D := insert (.group none) ((anchors ∪ tags) ∪ changed.image Label.fresh)
  have rowMem {u : Node T d} (lo : nodeHour O u ≤ z) : row O z u ∈ rows := by
    rcases hit u lo with hu|hu
    · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ hu)
    · exact Finset.mem_union_right _ (Finset.mem_powerset.mpr hu)
  have pinMem {u : Node T d} (lo : nodeHour O u ≤ z) : pin O z u ∈ pins := by
    cases h : pin O z u with
    | none => exact Finset.mem_insert_self _ _
    | some i =>
      obtain ⟨a,hi⟩ := (pin_some O).mp h
      have live := (mem_living O).mpr ⟨(attached_hours O a).1.trans lo,hi⟩
      exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ live)
  have cr : rows.card ≤ (2+d*B)+2^(2*d+2) := by
    have e := (Finset.card_union_le (L.image (row O z)) R.powerset).trans
      (Nat.add_le_add Finset.card_image_le (le_refl _))
    rw [Finset.card_powerset] at e
    exact e.trans (Nat.add_le_add lcap (Nat.pow_le_pow_right (by decide : 0<2) rcap))
  have cp : pins.card ≤ 11*d+2 := (Finset.card_insert_le _ _).trans (by
    have h := (Finset.card_image_le (s := living O z) (f := some)).trans (living_bound O tot z); omega)
  have ct : tags.card ≤ t * (((2+d*B)+2^(2*d+2))*(11*d+2)) := by
    apply Finset.card_image_le.trans
    simpa only [Finset.card_product,Finset.card_univ,Fintype.card_fin] using
      Nat.mul_le_mul_left t (Nat.mul_le_mul cr cp)
  have ca : anchors.card ≤ Fintype.card (Coord d)*t := Finset.card_image_le.trans (by simp)
  have cc : changed.card ≤ 1 := Finset.card_le_one.mpr fun _ m _ n => stamp_inj O
    ((Finset.mem_filter.mp m).2.trans (Finset.mem_filter.mp n).2.symm)
  refine ⟨D,?_,?_⟩
  · have h := (Finset.card_insert_le (Label.group none) ((anchors ∪ tags) ∪ changed.image Label.fresh))
    have h₁ := Finset.card_union_le (anchors ∪ tags) (changed.image Label.fresh)
    have h₂ := Finset.card_union_le anchors tags
    have h₃ := (Finset.card_image_le (s := changed) (f := Label.fresh)).trans cc
    dsimp only [D]; unfold allowance; rw [Nat.add_mul,Nat.add_mul]; nlinarith
  · intro v basic
    have fresh (v : Vertex T d t) (eq : stamp O v = c+1) : Label.fresh v ∈ D :=
      Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,eq⟩)))
    rcases v with ⟨u,j,x⟩|q|⟨i,k,x⟩
    · by_cases past : stamp O (fiber u j x) ≤ c
      · simp only [key,past,if_true]
        apply Finset.mem_insert_of_mem; apply Finset.mem_union_left; apply Finset.mem_union_right
        have lo : nodeHour O u ≤ z := ready O past
        exact Finset.mem_image.mpr ⟨(j,row O z u,pin O z u),Finset.mem_product.mpr
          ⟨Finset.mem_univ _,Finset.mem_product.mpr ⟨rowMem lo,pinMem lo⟩⟩,rfl⟩
      · simp only [key,past,if_false] at basic ⊢; exact fresh _ basic
    · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ q))))
    · by_cases past : stamp O (mark i k x) ≤ c
      · simp only [key,past,if_true] at basic ⊢
        cases e : groupTag O _ i k with
        | none => exact Finset.mem_insert_self _ _
        | some p => rw [e] at basic; exact False.elim basic
      · simp only [key,past,if_false] at basic ⊢; exact fresh _ basic

end Lax833301Proofs.SweepCounts
