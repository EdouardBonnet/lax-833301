import Lax833301Proofs.TrackClocks
import Mathlib.Order.Preorder.Finite

namespace Lax833301Proofs.TrackNames

open Lax833301 Lax833301.ThreePartition Lax833301.Tracks Lax833301.Schedules
open Lax833301Proofs.TrackStructure Lax833301Proofs.TrackClocks

variable {I : Instance} (S : Schedule I)

def name (i k : ℕ) := 2*((k+1)%2) + (i.testBit k).toNat
lemma name_lt (i k : ℕ) : name i k < 4 := by unfold name; cases i.testBit k <;> simp <;> omega
lemma name_parity (i k : ℕ) : name i k / 2 = (k+1)%2 := by unfold name; cases i.testBit k <;> simp <;> omega

def Gap (u r x : ℕ) := S.t (.name u r true) ≤ x ∧ x < S.t (.name (u+1) r false)

lemma gap_bounds {u r x : ℕ} (hu : u < stages I) (hr : r < 4) (gap : Gap S u r x) :
    S.t (.stage u false) < x ∧ x < S.t (.stage u true) :=
  ⟨(S.lt (a := .stage u false) (b := .name u r true) hu ⟨hu.le,hr⟩ rfl).trans_le gap.1,
    gap.2.trans (S.lt (a := .name (u+1) r false) (b := .stage u true) ⟨hu,hr⟩ hu rfl)⟩

lemma gap_parity {u r x : ℕ} (hu : u < stages I) (hr : r < 4) (gap : Gap S u r x) :
    r/2 = (u%nameLength I+1)%2 := by
  by_contra ne
  have h := S.lt (a := .name (u+1) r false) (b := .name u r true) ⟨hu,hr⟩ ⟨hu.le,hr⟩
    (.inr ⟨rfl,by simp [crossed,ne]⟩)
  exact (gap.2.trans h).not_ge gap.1

lemma gap_unique {u r s x y : ℕ} (hu : u < stages I) (hr : r < 4) (hs : s < 4)
    (gx : Gap S u r x) (gy : Gap S u s y) : r = s := by
  by_contra ne
  have parR := gap_parity S hu hr gx; have parS := gap_parity S hu hs gy
  have flip {a b : ℕ} (ha : a < 4) (hb : b < 4) (neq : a ≠ b) (eq : a/2 = b/2) : b = a ^^^ 1 := by
    interval_cases a <;> interval_cases b <;> norm_num at * <;> decide
  have arcR := S.lt (a := .name (u+1) r false) (b := .name u s true) ⟨hu,hr⟩ ⟨hu.le,hs⟩
    (.inr ⟨rfl,by simpa [crossed,parR] using flip hr hs ne (parR.trans parS.symm)⟩)
  have arcS := S.lt (a := .name (u+1) s false) (b := .name u r true) ⟨hu,hs⟩ ⟨hu.le,hr⟩
    (.inr ⟨rfl,by simpa [crossed,parS] using flip hs hr (Ne.symm ne) (parS.trans parR.symm)⟩)
  exact (gx.2.trans (arcR.trans_le gy.1)).not_ge (gy.2.trans (arcS.trans_le gx.1)).le

lemma find_gap (i : Fin (items I)) (k : Fin (nameLength I)) :
    ∃ u < stages I, Gap S u (name i k) (S.t (.bit i k)) := by
  let r := name i k; have hr : r < 4 := name_lt i k
  have first := S.lt (a := .name 0 r false) (b := .boundary 0) ⟨Nat.zero_le _,hr⟩ (Nat.zero_le _) ⟨rfl,rfl⟩
  have final := S.lt (a := .boundary (items I)) (b := .name (stages I) r true) le_rfl ⟨le_rfl,hr⟩ ⟨rfl,rfl⟩
  have lock := window_spec S i; have probe := bits_inside S i.isLt k.isLt
  have early := (first.trans_le (boundary_mono S (Nat.zero_le _) (window S i).isLt.le)).trans_le lock.1
  have late := lock.2.trans (boundary_mono S (window S i).isLt (le_refl (items I)))
  have clear := S.nameFree i k (stages I) r i.isLt k.isLt le_rfl hr rfl
  have last : S.t (.bit i k) < S.t (.name (stages I) r false) :=
    lt_of_not_ge (fun h => clear ⟨h,probe.2.trans (late.trans_lt final)⟩)
  obtain ⟨u,hu,before,after⟩ := crossing (fun u => S.t (.name u r false)) _ _ (early.trans probe.1).le last
  exact ⟨u,hu,le_of_not_gt (fun h => S.nameFree i k u r i.isLt k.isLt hu.le hr rfl ⟨before,h⟩),after⟩

noncomputable def stageAt (i : Fin (items I)) (k : Fin (nameLength I)) := (find_gap S i k).choose
lemma stage_spec (i : Fin (items I)) (k : Fin (nameLength I)) :
    stageAt S i k < stages I ∧ Gap S (stageAt S i k) (name i k) (S.t (.bit i k)) := (find_gap S i k).choose_spec

lemma stage_range (i : Fin (items I)) (k : Fin (nameLength I)) :
    (window S i).val*nameLength I ≤ stageAt S i k ∧ stageAt S i k < ((window S i).val+1)*nameLength I := by
  let u := stageAt S i k; let j := u/nameLength I
  obtain ⟨hu,g⟩ := stage_spec S i k
  have hh := name_pos I
  have hj : j < items I := (Nat.div_lt_iff_lt_mul hh).mpr hu
  have lhs : j*nameLength I ≤ u := Nat.div_mul_le_self _ _
  have rhs : u < (j+1)*nameLength I := by
    have e := Nat.div_add_mod u (nameLength I); have := Nat.mod_lt u hh
    dsimp [j]; rw [Nat.add_mul,one_mul]; rw [Nat.mul_comm (nameLength I)] at e; omega
  have w := stage_window S hj lhs rhs
  have b := gap_bounds S hu (name_lt i k) g
  have inside := bits_inside S i.isLt k.isLt; have lock := window_spec S i
  have a : S.t (.boundary j) < S.t (.bit i k) := w.1.trans b.1
  have a' : S.t (.bit i k) < S.t (.boundary (j+1)) := b.2.trans w.2
  have c := lock.1.trans_lt inside.1; have c' := inside.2.trans_le lock.2
  have eq : j = (window S i).val := by
    rcases lt_trichotomy j (window S i).val with lt | e | gt
    · exact False.elim ((a'.trans_le (boundary_mono S lt (window S i).isLt.le)).not_ge c.le)
    · exact e
    · exact False.elim ((c'.trans_le (boundary_mono S gt hj.le)).not_ge a.le)
  rw [← eq]; exact ⟨lhs,rhs⟩

lemma stage_mono (i : Fin (items I)) {k l : Fin (nameLength I)} (hkl : k ≤ l) : stageAt S i k ≤ stageAt S i l := by
  obtain ⟨hk,gk⟩ := stage_spec S i k; obtain ⟨hl,gl⟩ := stage_spec S i l
  by_contra! rev
  have h := before_stage S rev hk
  have left := (gap_bounds S hl (name_lt i l) gl).2
  have right := (gap_bounds S hk (name_lt i k) gk).1
  exact (left.trans (h.trans right)).not_ge (bit_mono S i.isLt hkl l.isLt)

private lemma strict_from_steps {n : ℕ} (f : Fin n → Fin n)
    (step : ∀ {x y : Fin n}, x.val+1 = y.val → f x < f y) : StrictMono f := by
  cases n with
  | zero => exact fun x => Fin.elim0 x
  | succ n => exact Fin.strictMono_iff_lt_succ.mpr (fun j => step rfl)

lemma stage_exact (i : Fin (items I)) (k : Fin (nameLength I)) :
    stageAt S i k = (window S i).val * nameLength I + k.val := by
  let offset (x : Fin (nameLength I)) : Fin (nameLength I) :=
    ⟨stageAt S i x-(window S i).val*nameLength I,by have h := stage_range S i x; rw [Nat.add_mul,one_mul] at h; omega⟩
  have sep {x y : Fin (nameLength I)} (hxy : x.val+1 = y.val) : offset x < offset y := by
    have h := stage_mono S i (k := x) (l := y) (by change x.val ≤ y.val; omega)
    have ne : stageAt S i x ≠ stageAt S i y := by
      intro e
      obtain ⟨hx,gx⟩ := stage_spec S i x; obtain ⟨hy,gy⟩ := stage_spec S i y
      have a := gap_parity S hx (name_lt i x) gx; have b := gap_parity S hy (name_lt i y) gy
      rw [name_parity,e] at a; rw [name_parity] at b; omega
    change stageAt S i x-_ < stageAt S i y-_; have := (stage_range S i x).1; omega
  have mono := strict_from_steps offset sep
  have eq := congrArg Fin.val (congrFun mono.eq_id k)
  change stageAt S i k - _ = k.val at eq; have := (stage_range S i k).1; omega

lemma one_per_window : Function.Injective (window S) := by
  intro i j hij; apply Fin.ext; apply Nat.eq_of_testBit_eq
  intro k; by_cases hk : k < nameLength I
  · let l : Fin (nameLength I) := ⟨k,hk⟩
    obtain ⟨hu,gi⟩ := stage_spec S i l; obtain ⟨_,gj⟩ := stage_spec S j l
    have same : stageAt S j l = stageAt S i l := by simp [stage_exact,hij]
    rw [same] at gj
    have names := gap_unique S hu (name_lt i l) (name_lt j l) gi gj
    have bits : (i.val.testBit k).toNat = (j.val.testBit k).toNat := Nat.add_left_cancel names
    cases a : i.val.testBit k <;> cases b : j.val.testBit k <;> simp_all
  · have bound : items I ≤ 2^nameLength I := Nat.le_pow_clog (by decide) _
    have h' := bound.trans (Nat.pow_le_pow_right (by decide : 0 < 2) (le_of_not_gt hk))
    rw [Nat.testBit_lt_two_pow (i.isLt.trans_le h'), Nat.testBit_lt_two_pow (j.isLt.trans_le h')]

end Lax833301Proofs.TrackNames
