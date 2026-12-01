import Lax833301Proofs.TrackNames

namespace Lax833301Proofs.TrackSizes

open Lax833301 Lax833301.ThreePartition Lax833301.Tracks Lax833301.Schedules
open Lax833301Proofs.TrackStructure Lax833301Proofs.TrackClocks Lax833301Proofs.TrackNames

variable {I : Instance} (S : Schedule I)

lemma opens_mono {v w : ℕ} (h : v ≤ w) (hw : w < slots I) : S.t (.slot v false) ≤ S.t (.slot w false) := by
  apply walk (f := fun i => S.t (.slot i false)) _ h hw
  intro k hk; cases k with
  | zero => exact S.lt (a := .slot 0 false) (b := .slot 1 false) (slots_pos I) hk ⟨rfl,rfl⟩
  | succ k =>
    have h₁ := S.lt (a := .slot (k+1) false) (b := .slot k true) (by change _ < _; omega) (by change _ < _; omega) (.inr rfl)
    exact h₁.trans (S.lt (a := .slot k true) (b := .slot (k+2) false) (by change _ < _; omega) hk rfl)

def cut (v : ℕ) := if v = slots I then S.t (.slot (slots I-1) true) else S.t (.slot v false)

abbrev Letter (I : Instance) := Σ i : Fin (items I), Fin (2*I.size i)

private theorem weight (i : Fin (items I)) : itemSize I i = I.size i := by simp [itemSize,i.isLt]

def stamp (l : Letter I) := S.t (.letter l.1 l.2)

lemma slot_exists (l : Letter I) : ∃ v : Fin (slots I),
    S.t (.slot v false) ≤ stamp S l ∧ stamp S l < cut S (v.val+1) ∧ v.val%2 = l.2.val%2 := by
  obtain ⟨i,k⟩ := l; let x := S.t (.letter i k)
  have hk : k.val < 2*itemSize I i := by rw [weight]; exact k.isLt
  have h := letters_inside S i.isLt hk; have lock := window_spec S i; have hn := slots_pos I
  have start := S.lt (a := .slot 0 false) (b := .boundary 0) hn (Nat.zero_le _) (.inl ⟨rfl,rfl⟩)
  have finish := S.lt (a := .boundary (items I)) (b := .slot (slots I-1) true) le_rfl (by change _ < _; omega) (.inl ⟨rfl,by omega⟩)
  have a := (start.trans_le (boundary_mono S (Nat.zero_le _) (window S i).isLt.le)).trans_le lock.1
  have b := (lock.2.trans (boundary_mono S (window S i).isLt le_rfl)).trans_lt finish
  have first : cut S 0 ≤ x := by simpa only [cut,if_neg hn.ne,x] using (a.trans h.1).le
  have last : x < cut S (slots I) := by simpa [cut,x] using h.2.trans b
  obtain ⟨v,hv,before,after⟩ := crossing (cut S) (slots I) x first last
  have lo : S.t (.slot v false) ≤ x := by simpa [cut,hv.ne] using before
  have hi : x < S.t (.slot v true) := by
    by_cases lastV : v+1 = slots I
    · simpa [cut,← lastV] using after
    · have a' : x < S.t (.slot (v+1) false) := by simpa [cut,lastV] using after
      exact a'.trans (S.lt (a := .slot (v+1) false) (b := .slot v true) (by change _ < _; omega) hv (.inr rfl))
  exact ⟨⟨v,hv⟩,lo,after,by by_contra ne; exact S.sizeFree i k v i.isLt hk hv ne ⟨lo,hi⟩⟩

noncomputable def slot (l : Letter I) : Fin (slots I) := (slot_exists S l).choose
lemma slot_spec (l : Letter I) : S.t (.slot (slot S l) false) ≤ stamp S l ∧
    stamp S l < cut S ((slot S l).val+1) ∧ (slot S l).val%2 = l.2.val%2 := (slot_exists S l).choose_spec

lemma slot_mono {a b : Letter I} (h : stamp S a ≤ stamp S b) : (slot S a).val ≤ (slot S b).val := by
  by_contra! rev
  have hb := (slot_spec S b).2.1
  have ha := (slot_spec S a).1
  have h' : (slot S b).val+1 < slots I := lt_of_le_of_lt rev (slot S a).isLt
  rw [cut,if_neg h'.ne] at hb
  exact (hb.trans_le ((opens_mono S rev (slot S a).isLt).trans ha)).not_ge h

private lemma in_item (i : Fin (items I)) {k l : Fin (2*I.size i)} (h : k ≤ l) :
    (slot S ⟨i,k⟩).val ≤ (slot S ⟨i,l⟩).val :=
  slot_mono S (letter_mono S i.isLt h (by rw [weight]; exact l.isLt))

private lemma before_item {i j : Fin (items I)} (h : window S i < window S j)
    (k : Fin (2*I.size i)) (l : Fin (2*I.size j)) : stamp S ⟨i,k⟩ < stamp S ⟨j,l⟩ := by
  have a := (letters_inside S i.isLt (k := k.val) (by rw [weight]; exact k.isLt)).2
  have b := (letters_inside S j.isLt (k := l.val) (by rw [weight]; exact l.isLt)).1
  exact a.trans_le ((window_spec S i).2.trans ((boundary_mono S h (window S j).isLt.le).trans ((window_spec S j).1.trans b.le)))

private lemma item_length (i : Fin (items I)) : 0 < 2*I.size i := by have := weight_pos I i.isLt; rw [weight] at this; omega

private lemma across_items {i j : Fin (items I)} (h : window S i < window S j)
    (k : Fin (2*I.size i)) (l : Fin (2*I.size j)) : (slot S ⟨i,k⟩).val < (slot S ⟨j,l⟩).val := by
  let last : Fin (2*I.size i) := ⟨2*I.size i-1,by have := item_length i; omega⟩
  let first : Fin (2*I.size j) := ⟨0,item_length j⟩
  have le := slot_mono S (before_item S h last first).le
  have a := (slot_spec S ⟨i,last⟩).2.2; have b := (slot_spec S ⟨j,first⟩).2.2
  change _%2 = (2*I.size i-1)%2 at a; change _%2 = 0%2 at b
  have pos := item_length i
  have strict : (slot S ⟨i,last⟩).val < (slot S ⟨j,first⟩).val := by omega
  exact (in_item S i (k := k) (l := last) (by change k.val ≤ 2*I.size i-1; have := k.isLt; omega)).trans_lt
    (strict.trans_le (in_item S j (k := first) (l := l) (Nat.zero_le _)))

lemma slot_inj : Function.Injective (slot S) := by
  rintro ⟨i,k⟩ ⟨j,l⟩ eq
  rcases lt_trichotomy (window S i) (window S j) with a | a | a
  · exact False.elim ((across_items S a k l).ne (congrArg Fin.val eq))
  · have e := one_per_window S a; subst j
    have strict {u v : Fin (2*I.size i)} (huv : u < v) : (slot S ⟨i,u⟩).val < (slot S ⟨i,v⟩).val := by
      let next : Fin (2*I.size i) := ⟨u.val+1,lt_of_le_of_lt huv v.isLt⟩
      have le := in_item S i (k := u) (l := next) (Nat.le_succ _)
      have p := (slot_spec S ⟨i,u⟩).2.2; have q := (slot_spec S ⟨i,next⟩).2.2
      change (slot S ⟨i,u⟩).val%2 = u.val%2 at p
      change (slot S ⟨i,next⟩).val%2 = (u.val+1)%2 at q
      have diff : (slot S ⟨i,u⟩).val < (slot S ⟨i,next⟩).val := by omega
      exact diff.trans_le (in_item S i (k := next) huv)
    rcases lt_trichotomy k l with lt | rfl | gt
    · exact False.elim ((strict lt).ne (congrArg Fin.val eq))
    · rfl
    · exact False.elim ((strict gt).ne (congrArg Fin.val eq.symm))
  · exact False.elim ((across_items S a l k).ne (congrArg Fin.val eq.symm))

noncomputable def bin (i : Fin (items I)) : Fin I.m := ⟨(window S i).val/3,by have h := (window S i).isLt; dsimp [items] at h; omega⟩

lemma slot_bin (l : Letter I) :
    (bin S l.1).val * (2*I.b) ≤ (slot S l).val ∧ (slot S l).val < ((bin S l.1).val+1)*(2*I.b) := by
  obtain ⟨i,k⟩ := l
  let b := (bin S i).val; let w := (window S i).val; let L := 2*I.b
  have cap : 0 < L := Nat.mul_pos (by decide) (capacity_pos I)
  have div : b = w/3 := rfl
  have bnd : 0 ≤ w ∧ w < items I := ⟨Nat.zero_le _,(window S i).isLt⟩
  have bm : b < I.m := (bin S i).isLt
  have total : slots I = I.m*L := by dsimp [L,slots]; ring
  have lock := window_spec S i
  have inside (l : Fin (2*I.size i)) := letters_inside S i.isLt (k := l.val) (by rw [weight]; exact l.isLt)
  have lower : b*L ≤ (slot S ⟨i,k⟩).val := by
    by_cases bz : b = 0
    · simp [bz]
    · have bj : 3*b < items I := by dsimp [items]; omega
      have mid : binBoundary I (3*b) (b*L) := by refine ⟨by omega,bj,by omega,?_⟩; dsimp [L]; rw [show 3*b/3=b by omega]; ring
      have sj : b*L < slots I := by rw [total]; exact Nat.mul_lt_mul_of_pos_right bm cap
      have start := S.lt (a := .slot (b*L) false) (b := .boundary (3*b)) sj bj.le (.inr mid)
      have before : S.t (.slot (b*L) false) < stamp S ⟨i,k⟩ :=
        start.trans_le ((boundary_mono S (b := w) (by omega) bnd.2.le).trans (lock.1.trans (inside k).1.le))
      by_contra! back
      have e := (slot_spec S ⟨i,k⟩).2.1
      rw [cut,if_neg (show (slot S ⟨i,k⟩).val+1 ≠ slots I by omega)] at e
      exact (e.trans_le (opens_mono S back sj)).not_ge before.le
  refine ⟨lower,?_⟩
  by_cases lastBin : b+1 = I.m
  · change (slot S ⟨i,k⟩).val < (b+1)*L; rw [lastBin,← total]; exact (slot S _).isLt
  let v := (b+1)*L
  have bj : 3*(b+1) < items I := by dsimp [items]; omega
  have vpos : 0 < v := Nat.mul_pos (Nat.succ_pos _) cap
  have vn : v < slots I := by rw [total]; exact Nat.mul_lt_mul_of_pos_right (by omega) cap
  have mid : binBoundary I (3*(b+1)) (v-1+1) := by
    refine ⟨by omega,bj,by omega,?_⟩; rw [Nat.sub_add_cancel vpos,show 3*(b+1)/3=b+1 by omega]; dsimp [v,L]; ring
  have stop := S.lt (a := .boundary (3*(b+1))) (b := .slot (v-1) true) bj.le (by change _ < _; omega) (.inr mid)
  let last : Fin (2*I.size i) := ⟨2*I.size i-1, by have := item_length i; omega⟩
  have after : stamp S ⟨i,last⟩ < S.t (.slot (v-1) true) :=
    (inside last).2.trans_le (lock.2.trans ((boundary_mono S (b := 3*(b+1)) (by change w+1 ≤ _; omega) bj.le).trans stop.le))
  have upper : (slot S ⟨i,last⟩).val ≤ v := by
    by_contra! hg
    have good := (slot S ⟨i,last⟩).isLt
    have next := S.lt (a := .slot (v-1) true) (b := .slot (v+1) false) (by change _ < _; omega) (by change _ < _; omega) (by change _ = _+2; omega)
    exact after.not_ge (next.le.trans ((opens_mono S hg good).trans (slot_spec S ⟨i,last⟩).1))
  have odd := (slot_spec S ⟨i,last⟩).2.2; change _%2 = (2*I.size i-1)%2 at odd
  have even : v%2 = 0 := by dsimp [v,L]; rw [show (b+1)*(2*I.b) = ((b+1)*I.b)*2 by ring]; simp
  have pos := item_length i
  have strict : (slot S ⟨i,last⟩).val < v := by omega
  exact (in_item S i (k := k) (l := last) (by change k.val ≤ 2*I.size i-1; have := k.isLt; omega)).trans_lt strict

end Lax833301Proofs.TrackSizes
