import Lax833301Proofs.Placement
import Lax833301Proofs.TrackNames

namespace Lax833301Proofs.Calendar

open Lax833301 Lax833301.ThreePartition Lax833301.Tracks Lax833301.Schedules
open Lax833301Proofs.TrackStructure Lax833301Proofs.Placement Lax833301Proofs.TrackNames

variable {I : Instance} (P : Layout I)

private def period (I : Instance) := 40+16*nameLength I
private def tick (I : Instance) (v k : ℕ) := v*period I+k

lemma tick_lt {v w a b : ℕ} (h : v < w) (ha : a < period I) : tick I v a < tick I w b := by
  have hh := Nat.mul_le_mul_right (period I) h; rw [Nat.succ_mul] at hh; unfold tick; omega

lemma tick_same (v : ℕ) {a b : ℕ} (h : a < b) : tick I v a < tick I v b := Nat.add_lt_add_left h _

private def pos (i : ℕ) := if h : i < items I then (P.pos ⟨i,h⟩).val else 0
private def who (w : ℕ) := if h : w < items I then (P.pos.symm ⟨w,h⟩).val else 0
private def wanted (u : ℕ) := name (who P (u/nameLength I)) (u%nameLength I)
private def newOff (u r : ℕ) := if r = wanted P u then 8 else if r/2 = (u%nameLength I+1)%2 then 5 else 1
private def oldOff (u r : ℕ) := if r = wanted P u then 6 else if r/2 = (u%nameLength I+1)%2 then 9 else 2
private def stageTick (u a : ℕ) := tick I (P.cut (u/nameLength I)) (16+16*(u%nameLength I)+a)

/-- Each window starts in the block of its first size letter. At the common
boundary the next slot has opened and the previous slot has yet to close. -/
def time : Label → ℕ
  | .entry => tick I 0 0
  | .exit => tick I (slots I) (24+16*nameLength I)
  | .gate => tick I 0 11
  | .collector => tick I (slots I) 9
  | .item i false => tick I (P.cut (pos P i)) 13
  | .item i true => tick I (P.cut (pos P i+1)) 7
  | .bit i k => tick I (P.cut (pos P i)) (16+16*k+7)
  | .letter i k => tick I (P.cut (pos P i)+k) (16+16*nameLength I)
  | .boundary j => tick I (P.cut j) 10
  | .stage u false => stageTick P u 0
  | .stage u true => stageTick P u 10
  | .slot v false => tick I v 8
  | .slot v true => tick I (v+1) 12
  | .name u r false => if u=0 then tick I 0 (1+r) else stageTick P (u-1) (newOff P (u-1) r)
  | .name u r true => if u=stages I then tick I (slots I) (16+r) else stageTick P u (oldOff P u r)

private lemma pos_lt {i : ℕ} (hi : i < items I) : pos P i < items I := by simp [pos,hi]
private lemma end_item {i : ℕ} (hi : i < items I) : P.cut (pos P i+1) = P.cut (pos P i)+2*itemSize I i := by
  simpa [pos,itemSize,hi] using P.step ⟨i,hi⟩
private lemma off_bounds (u r : ℕ) : 0 < newOff P u r ∧ newOff P u r < 10 ∧ 0 < oldOff P u r ∧ oldOff P u r < 10 := by
  unfold newOff oldOff; split_ifs <;> decide

private theorem stage_group {u : ℕ} (hu : u < stages I) : u/nameLength I < items I :=
  (Nat.div_lt_iff_lt_mul (name_pos I)).mpr hu

private theorem stage_phase {u a : ℕ} (ha : a ≤ 10) : 16+16*(u%nameLength I)+a < period I := by
  have := Nat.mod_lt u (name_pos I); unfold period; omega

private lemma stage_lex {u v a b : ℕ} (huv : u < v) (hv : v < stages I) (ha : a ≤ 10) :
    stageTick P u a < stageTick P v b := by
  have le := Nat.div_le_div_right (c := nameLength I) huv.le
  rcases Nat.eq_or_lt_of_le le with eq | lt
  · unfold stageTick; rw [eq]; apply tick_same
    have x := Nat.div_add_mod u (nameLength I); have y := Nat.div_add_mod v (nameLength I); rw [eq] at x; omega
  · exact tick_lt (strict P lt (stage_group hv).le) (stage_phase ha)

private lemma same_stage (u : ℕ) {a b : ℕ} (h : a < b) : stageTick P u a < stageTick P u b := tick_same _ (by omega)

private lemma stage_after_boundary {j u : ℕ} (e : u = j*nameLength I) : time P (.boundary j) < time P (.stage u false) := by
  subst u; simp only [time,stageTick,Nat.mul_div_cancel _ (name_pos I)]; apply tick_same; omega

private lemma stage_before_boundary {j u : ℕ} (hu : u < stages I) (hj : j ≤ items I) (e : u+1 = j*nameLength I) :
    time P (.stage u true) < time P (.boundary j) := by
  have div : u/nameLength I < j := (Nat.div_lt_iff_lt_mul (name_pos I)).mpr (by omega)
  exact tick_lt (strict P div hj) (stage_phase (by decide))

private lemma cross_offsets (u r : ℕ) (hr : r < 4) : newOff P u r < oldOff P u (crossed I u r) := by
  have hp := name_parity (who P (u/nameLength I)) (u%nameLength I)
  change wanted P u / 2 = _ at hp
  have hw : wanted P u < 4 := name_lt _ _
  generalize he : wanted P u = w at hp hw ⊢
  unfold newOff oldOff crossed
  rw [he]
  have par : (u%nameLength I+1)%2 = w/2 := hp.symm
  rw [par]
  interval_cases r <;> interval_cases w <;> decide

private lemma same_name {u r : ℕ} (hu : u ≤ stages I) (hr : r < 4) :
    time P (.name u r false) < time P (.name u r true) := by
  have hh := name_pos I; have hn := items_pos I; have nonzero := Nat.mul_pos hn hh
  change 0 < stages I at nonzero
  by_cases z : u=0
  · subst u; simp only [time,if_true,if_neg nonzero.ne,stageTick,Nat.zero_div,Nat.zero_mod,P.first]
    apply tick_same; omega
  · simp only [time,if_neg z]
    by_cases lastU : u = stages I
    · rw [if_pos lastU]
      have a := stage_group (show u-1 < stages I by omega)
      rw [← last P]; exact tick_lt (strict P a le_rfl) (stage_phase (off_bounds P _ _).2.1.le)
    · rw [if_neg lastU]; exact stage_lex P (by omega) (by omega) (off_bounds P _ _).2.1.le

private lemma tick_le_lt {v w a b : ℕ} (h : v ≤ w) (hab : a < b) : tick I v a < tick I w b :=
  Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_right _ h) hab

private lemma bin_cut {j k : ℕ} (h : binBoundary I j k) : P.cut j = k := by
  obtain ⟨_,hj,hmod,rfl⟩ := h
  have e : 3*(j/3) = j := by omega
  have b := P.bins (j/3) (by dsimp [items] at hj; omega)
  rwa [e] at b

lemma respects {a b : Label} (ha : Valid I a) (hb : Valid I b) (h : precedes I a b) : time P a < time P b := by
  cases a <;> cases b <;> (repeat' cases_type Bool) <;> simp only [precedes] at h <;> try contradiction
  all_goals simp only [Valid] at ha hb
  all_goals first
    | exact stage_after_boundary P h
    | exact stage_before_boundary P ha hb h
    | exact same_name P ha.1 ha.2
    | skip
  all_goals try (obtain ⟨rfl,rfl⟩ := h)
  all_goals try (obtain rfl := h)
  all_goals simp only [time,Nat.zero_add,Nat.add_zero,Nat.sub_self,Nat.add_sub_cancel,if_pos rfl,
    P.first,last P] at *
  all_goals first
    | apply tick_same; omega
    | exact False.elim h
    | skip
  case gate.item.false => exact tick_le_lt (Nat.zero_le _) (by decide)
  case stage.stage.true.false => exact stage_lex P (by omega) hb (by decide)
  case stage.name.false.false => simp; exact same_stage P _ (off_bounds P _ _).1
  case stage.name.false.true => simp [ha.ne]; exact same_stage P _ (off_bounds P _ _).2.2.1
  case item.collector.true => rw [← last P]; exact tick_le_lt (mono P (pos_lt P ha) le_rfl) (by decide)
  case item.item.false.true => exact tick_lt (strict P (Nat.lt_succ_self _) (pos_lt P ha)) (by dsimp [period]; omega)
  case name.stage.false.true => simp; exact same_stage P _ (off_bounds P _ _).2.1
  case name.stage.true.true => simp [hb.ne]; exact same_stage P _ (off_bounds P _ _).2.2.2
  case name.name.false.true.inl => exact same_name P ha.1 ha.2
  case name.name.false.true.inr =>
    rename_i u' r u s e; obtain ⟨rfl,rfl⟩ := e
    have ne : u ≠ stages I := by omega
    simp [ne]; exact same_stage P _ (cross_offsets P _ _ ha.2)
  case slot.exit.true => rw [h]; apply tick_same; omega
  case slot.slot.false.true.inr => rename_i e; rw [e]; exact tick_same _ (by decide)
  case slot.boundary.false.inr => rename_i e; rw [bin_cut P e]; exact tick_same _ (by decide)
  case boundary.slot.true =>
    rcases h with ⟨rfl,e⟩ | h
    · rw [last P,e]; exact tick_same _ (by decide)
    · rw [bin_cut P h]; exact tick_same _ (by decide)
  case bit.letter => obtain ⟨rfl,_,rfl⟩ := h; simp only [Nat.add_zero]; apply tick_same; omega
  case letter.item.true => obtain ⟨rfl,_⟩ := h; rw [end_item P hb]; exact tick_lt (by omega) (by dsimp [period]; omega)
  all_goals exact tick_lt (by omega) (by dsimp [period]; omega)

private lemma even_cut {j : ℕ} (hj : j ≤ items I) : P.cut j % 2 = 0 := by
  induction j with
  | zero => rw [P.first]
  | succ j ih =>
    let w : Fin (items I) := ⟨j,hj⟩; let i := P.pos.symm w
    have eq := P.step i; have e : P.pos i = w := P.pos.apply_symm_apply _
    rw [e] at eq; change P.cut (j+1) = P.cut j + 2*I.size i at eq
    rw [eq]; have := ih (by omega); omega

private lemma clear_item {i j : ℕ} (hi : i < items I) (hj : j ≤ items I) :
    ¬ (time P (.item i false) ≤ time P (.boundary j) ∧ time P (.boundary j) < time P (.item i true)) := by
  rintro ⟨a,b⟩; rcases le_or_gt j (pos P i) with early | late
  · exact a.not_gt (tick_le_lt (mono P early (pos_lt P hi).le) (by decide))
  · exact b.not_ge (tick_le_lt (mono P late hj) (by decide : 7 < 10)).le

private lemma clear_name {i k v r : ℕ} (hi : i < items I) (hk : k < nameLength I)
    (hv : v ≤ stages I) (h : r = name i k) :
    ¬ (time P (.name v r false) ≤ time P (.bit i k) ∧ time P (.bit i k) < time P (.name v r true)) := by
  rintro ⟨a,b⟩
  let w := pos P i; let u := w*nameLength I+k
  have hh := name_pos I; have hw : w < items I := pos_lt P hi
  have div : u/nameLength I = w := by dsimp [u]; rw [Nat.mul_comm w,Nat.mul_add_div hh,Nat.div_eq_of_lt hk,Nat.add_zero]
  have mod : u%nameLength I = k := by dsimp [u]; rw [Nat.mul_comm w,Nat.mul_add_mod,Nat.mod_eq_of_lt hk]
  have hu : u < stages I := (Nat.div_lt_iff_lt_mul hh).mp (div ▸ hw : u/nameLength I < items I)
  have whoW : who P w = i := by simp [who,w,pos,hi,P.pos.symm_apply_apply]
  have want : wanted P u = r := by rw [wanted,div,mod,whoW,h]
  have atBit : time P (.bit i k) = stageTick P u 7 := by simp [time,stageTick,div,mod,w]
  rw [atBit] at a b
  rcases le_or_gt v u with le | gt
  · have before : stageTick P v (oldOff P v r) < stageTick P u 7 := by
      rcases Nat.eq_or_lt_of_le le with rfl | lt
      · apply same_stage; simp [oldOff,want]
      · exact stage_lex P lt hu (off_bounds P _ _).2.2.2.le
    have e : v ≠ stages I := (lt_of_le_of_lt le hu).ne
    rw [time,if_neg e] at b; exact b.not_ge before.le
  · have after : stageTick P u 7 < stageTick P (v-1) (newOff P (v-1) r) := by
      rcases Nat.eq_or_lt_of_le (show u ≤ v-1 by omega) with e | lt
      · rw [← e]; apply same_stage; simp [newOff,want]
      · exact stage_lex P lt (by omega) (by decide)
    rw [time,if_neg (show v ≠ 0 by omega)] at a; exact a.not_gt after

private lemma clear_size {i k v : ℕ} (hi : i < items I) (par : v%2 ≠ k%2) :
    ¬ (time P (.slot v false) ≤ time P (.letter i k) ∧ time P (.letter i k) < time P (.slot v true)) := by
  rintro ⟨a,b⟩
  let j := P.cut (pos P i)+k
  have diff : v ≠ j := by dsimp [j]; have := even_cut P (pos_lt P hi).le; omega
  rcases lt_or_gt_of_ne diff with lt | gt
  · exact b.not_ge (tick_le_lt lt (by omega : 12 < 16+16*nameLength I)).le
  · exact a.not_gt (tick_lt gt (by dsimp [period]; omega))

lemma succeeds : (template I).Succeeds (time P ∘ tag I) := by
  intro p b eq
  change color b = test p at eq
  have eqn := congrArg Fin.val eq
  rcases p with j | (⟨i,k⟩ | ⟨i,k⟩) <;> rcases b with a | (⟨u,r⟩ | v)
  all_goals simp only [color,test,nameKind] at eqn
  case inl.inl => exact clear_item P a.isLt (Nat.le_of_lt_succ j.isLt)
  case inr.inl.inr.inl => exact clear_name P i.isLt k.isLt (Nat.le_of_lt_succ u.isLt) (by unfold name; omega)
  case inr.inr.inr.inr =>
    apply clear_size P i.isLt; intro par; rw [par] at eqn; split at eqn <;> contradiction
  all_goals try (split at eqn)
  all_goals simp at eqn <;> omega

end Lax833301Proofs.Calendar
