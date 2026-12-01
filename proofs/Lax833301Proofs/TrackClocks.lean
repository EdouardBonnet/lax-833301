import Lax833301Proofs.TrackStructure
import Lax833301.BaseSchedule

namespace Lax833301Proofs.TrackClocks

open Lax833301 Lax833301.ThreePartition Lax833301.Tracks Lax833301.Schedules
open Lax833301Proofs.TrackStructure

/-- Reading a clock at a track label. All inequalities below use valid labels. -/
structure Schedule (I : Instance) where
  t : Label → ℕ
  lt : ∀ {a b}, Valid I a → Valid I b → precedes I a b → t a < t b
  boundaryFree : ∀ i j, i < items I → j ≤ items I → ¬(t (.item i false) ≤ t (.boundary j) ∧ t (.boundary j) < t (.item i true))
  nameFree : ∀ i k u r, i < items I → k < nameLength I → u ≤ stages I → r < 4 →
    r = 2*((k+1)%2) + (i.testBit k).toNat →
    ¬(t (.name u r false) ≤ t (.bit i k) ∧ t (.bit i k) < t (.name u r true))
  sizeFree : ∀ i k v, i < items I → k < 2*itemSize I i → v < slots I → v%2 ≠ k%2 →
    ¬(t (.slot v false) ≤ t (.letter i k) ∧ t (.letter i k) < t (.slot v true))

noncomputable def ofClock (I : Instance) (f : (template I).Event → ℕ)
    (inc : (template I).Respects f) (ok : (template I).Succeeds f) : Schedule I := by
  classical
  let t (l : Label) := if h : Valid I l then f (eventOf I l h) else 0
  have read (l : Label) (h : Valid I l) : t l = f (eventOf I l h) := dif_pos h
  refine ⟨t,?_,?_,?_,?_⟩
  · intro a b ha hb hab; rw [read a ha,read b hb]; apply inc; change precedes I (tag I _) (tag I _); simpa using hab
  · intro i j hi hj
    rw [read _ (show Valid I (.item i false) from hi), read _ (show Valid I (.boundary j) from hj), read _ (show Valid I (.item i true) from hi)]
    exact ok (.inl ⟨j,Nat.lt_succ_of_le hj⟩) (.inl ⟨i,hi⟩) rfl
  · intro i k u r hi hk hu hr he
    rw [read _ (show Valid I (.name u r false) from ⟨hu,hr⟩),read _ (show Valid I (.bit i k) from ⟨hi,hk⟩),
      read _ (show Valid I (.name u r true) from ⟨hu,hr⟩)]
    apply ok (.inr (.inl (⟨i,hi⟩,⟨k,hk⟩))) (.inr (.inl (⟨u,Nat.lt_succ_of_le hu⟩,⟨r,hr⟩)))
    apply Fin.ext; change 3+r = 3+_; rw [he]
  · intro i k v hi hk hv hp
    rw [read _ (show Valid I (.slot v false) from hv),read _ (show Valid I (.letter i k) from ⟨hi,hk⟩),read _ (show Valid I (.slot v true) from hv)]
    apply ok (.inr (.inr ⟨⟨i,hi⟩,⟨k,by simpa [itemSize,hi] using hk⟩⟩)) (.inr (.inr ⟨v,hv⟩))
    change (if v%2 = 0 then (1:Kind) else 0) = (if k%2 = 0 then 0 else 1)
    split <;> split <;> first | rfl | omega

lemma walk {f : ℕ → ℕ} {n : ℕ} (step : ∀ i, i+1 < n → f i < f (i+1))
    {a b : ℕ} (hab : a ≤ b) (hb : b < n) : f a ≤ f b := by
  induction b,hab using Nat.le_induction with
  | base => rfl
  | succ b _ ih => exact (ih (by omega)).trans (step b hb).le

lemma walk_lt {f : ℕ → ℕ} {n : ℕ} (step : ∀ i, i+1 < n → f i < f (i+1))
    {a b : ℕ} (hab : a < b) (hb : b < n) : f a < f b :=
  (step a (by omega)).trans_le (walk step hab hb)

/-- Locate the first boundary after `x`; this also works when other events tie. -/
lemma crossing (p : ℕ → ℕ) (n x : ℕ) (first : p 0 ≤ x) (last : x < p n) :
    ∃ j < n, p j ≤ x ∧ x < p (j+1) := by
  have existsNext : ∃ k, x < p k := ⟨n,last⟩
  let k := Nat.find existsNext
  have after : x < p k := Nat.find_spec existsNext
  have le : k ≤ n := Nat.find_min' existsNext last
  have pos : 0 < k := by by_contra! h; rw [Nat.le_zero.mp h] at after; omega
  have before := Nat.find_min existsNext (show k-1 < k by omega)
  exact ⟨k-1,by omega,by omega,by rwa [Nat.sub_add_cancel pos]⟩

variable {I : Instance} (S : Schedule I)

lemma bit_mono {i : ℕ} (hi : i < items I) {u v : ℕ} (huv : u ≤ v) (hv : v < nameLength I) :
    S.t (.bit i u) ≤ S.t (.bit i v) := by
  apply walk (n := nameLength I) (f := fun k => S.t (.bit i k)) _ huv hv
  intro k hk; exact S.lt (a := .bit i k) (b := .bit i (k+1)) ⟨hi,by omega⟩ ⟨hi,hk⟩ ⟨rfl,rfl⟩

lemma letter_mono {i : ℕ} (hi : i < items I) {u v : ℕ} (huv : u ≤ v) (hv : v < 2*itemSize I i) :
    S.t (.letter i u) ≤ S.t (.letter i v) := by
  apply walk (n := 2*itemSize I i) (f := fun k => S.t (.letter i k)) _ huv hv
  intro k hk; exact S.lt (a := .letter i k) (b := .letter i (k+1)) ⟨hi,by omega⟩ ⟨hi,hk⟩ ⟨rfl,rfl⟩

lemma bits_inside {i k : ℕ} (hi : i < items I) (hk : k < nameLength I) :
    S.t (.item i false) < S.t (.bit i k) ∧ S.t (.bit i k) < S.t (.item i true) := by
  have hh := name_pos I; have ha := weight_pos I hi
  have a := S.lt (a := .item i false) (b := .bit i 0) hi ⟨hi,hh⟩ ⟨rfl,rfl⟩
  have b := S.lt (a := .bit i (nameLength I-1)) (b := .letter i 0) ⟨hi,by omega⟩ ⟨hi,by omega⟩ ⟨rfl,by omega,rfl⟩
  have c := S.lt (a := .letter i (2*itemSize I i-1)) (b := .item i true) ⟨hi,by omega⟩ hi ⟨rfl,by omega⟩
  exact ⟨a.trans_le (bit_mono S hi (Nat.zero_le _) hk),
    (bit_mono S hi (by omega) (by omega)).trans_lt (b.trans ((letter_mono S hi (Nat.zero_le _) (by omega)).trans_lt c))⟩

lemma letters_inside {i k : ℕ} (hi : i < items I) (hk : k < 2*itemSize I i) :
    S.t (.item i false) < S.t (.letter i k) ∧ S.t (.letter i k) < S.t (.item i true) := by
  have hh := name_pos I; have ha := weight_pos I hi
  have a := (bits_inside S hi (show nameLength I-1 < nameLength I by omega)).1
  have b := S.lt (a := .bit i (nameLength I-1)) (b := .letter i 0) ⟨hi,by omega⟩ ⟨hi,by omega⟩ ⟨rfl,by omega,rfl⟩
  have c := S.lt (a := .letter i (2*itemSize I i-1)) (b := .item i true) ⟨hi,by omega⟩ hi ⟨rfl,by omega⟩
  exact ⟨(a.trans b).trans_le (letter_mono S hi (Nat.zero_le _) hk),
    (letter_mono S hi (by omega) (by omega)).trans_lt c⟩

lemma window_exists (i : Fin (items I)) : ∃ j : Fin (items I),
    S.t (.boundary j) ≤ S.t (.item i false) ∧ S.t (.item i true) ≤ S.t (.boundary (j.val+1)) := by
  have p := S.lt (a := .boundary 0) (b := .gate) (Nat.zero_le _) trivial rfl
  have g := S.lt (a := .gate) (b := .item i false) trivial i.isLt trivial
  have a := S.lt (a := .item i false) (b := .item i true) i.isLt i.isLt rfl
  have f := S.lt (a := .item i true) (b := .collector) i.isLt trivial trivial
  have q := S.lt (a := .collector) (b := .boundary (items I)) trivial le_rfl rfl
  obtain ⟨j,hj,before,after⟩ := crossing (fun k => S.t (.boundary k)) (items I) _ (p.trans g).le (a.trans (f.trans q))
  exact ⟨⟨j,hj⟩,before,le_of_not_gt (fun h => S.boundaryFree i (j+1) i.isLt hj ⟨after.le,h⟩)⟩

noncomputable def window (i : Fin (items I)) := (window_exists S i).choose
lemma window_spec (i : Fin (items I)) :
    S.t (.boundary (window S i)) ≤ S.t (.item i false) ∧ S.t (.item i true) ≤ S.t (.boundary ((window S i).val+1)) :=
  (window_exists S i).choose_spec

lemma stage_duration {u : ℕ} (hu : u < stages I) : S.t (.stage u false) < S.t (.stage u true) :=
  (S.lt (a := .stage u false) (b := .name u 0 true) hu ⟨hu.le,by decide⟩ rfl).trans
    (S.lt (a := .name u 0 true) (b := .stage u true) ⟨hu.le,by decide⟩ hu rfl)

lemma stage_step {u : ℕ} (hu : u+1 < stages I) : S.t (.stage u true) < S.t (.stage (u+1) false) := by
  by_cases h : (u+1)%nameLength I = 0
  · let j := (u+1)/nameLength I
    have ej : j*nameLength I = u+1 := by have := Nat.div_add_mod (u+1) (nameLength I); simpa [j,h,Nat.mul_comm] using this
    have hj : j ≤ items I := by
      have hh := name_pos I; change u+1 < items I*nameLength I at hu
      exact ((Nat.div_lt_iff_lt_mul hh).mpr hu).le
    exact (S.lt (a := .stage u true) (b := .boundary j) (by change _ < _; omega) hj ej.symm).trans
      (S.lt (a := .boundary j) (b := .stage (u+1) false) hj hu ej.symm)
  · exact S.lt (a := .stage u true) (b := .stage (u+1) false) (by change _ < _; omega) hu ⟨rfl,h⟩

lemma begin_mono {u v : ℕ} (huv : u ≤ v) (hv : v < stages I) : S.t (.stage u false) ≤ S.t (.stage v false) :=
  walk (f := fun k => S.t (.stage k false)) (fun _ h => (stage_duration S (by omega)).trans (stage_step S h)) huv hv

lemma before_stage {u v : ℕ} (huv : u < v) (hv : v < stages I) : S.t (.stage u true) < S.t (.stage v false) :=
  (stage_step S (by omega)).trans_le (begin_mono S huv hv)

lemma end_mono {u v : ℕ} (huv : u ≤ v) (hv : v < stages I) : S.t (.stage u true) ≤ S.t (.stage v true) := by
  rcases Nat.eq_or_lt_of_le huv with rfl | h
  · rfl
  · exact ((before_stage S h hv).trans (stage_duration S hv)).le

lemma stage_window {j u : ℕ} (hj : j < items I) (left : j*nameLength I ≤ u) (right : u < (j+1)*nameLength I) :
    S.t (.boundary j) < S.t (.stage u false) ∧ S.t (.stage u true) < S.t (.boundary (j+1)) := by
  have hh := name_pos I
  have bound : (j+1)*nameLength I ≤ stages I := Nat.mul_le_mul_right _ hj
  have a := S.lt (a := .boundary j) (b := .stage (j*nameLength I) false) hj.le (by change _ < _; omega) rfl
  have b := S.lt (a := .stage ((j+1)*nameLength I-1) true) (b := .boundary (j+1)) (by change _ < _; omega) hj (by change _+1 = _; omega)
  exact ⟨a.trans_le (begin_mono S left (by omega)),(end_mono S (by omega) (by omega)).trans_lt b⟩

lemma boundary_mono {a b : ℕ} (hab : a ≤ b) (hb : b ≤ items I) : S.t (.boundary a) ≤ S.t (.boundary b) := by
  apply walk (f := fun k => S.t (.boundary k)) (n := items I+1) _ hab (by omega)
  intro j hj; have hh := name_pos I
  have right : j*nameLength I < (j+1)*nameLength I := by rw [Nat.add_mul]; omega
  have h := stage_window S (j := j) (by omega) le_rfl right
  exact h.1.trans ((stage_duration S (Nat.mul_lt_mul_of_pos_right (by omega) hh)).trans h.2)

end Lax833301Proofs.TrackClocks
