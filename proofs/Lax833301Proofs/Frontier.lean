import Lax833301Proofs.BaseBounds

namespace Lax833301Proofs.Frontier

open Lax833301 Lax833301.ThreePartition Lax833301.Tracks Lax833301.Schedules
open Lax833301Proofs.TrackStructure Lax833301Proofs.TrackClocks Lax833301Proofs.TrackNames Lax833301Proofs.TrackSizes
open Lax833301Proofs.BaseBounds

variable {I : Instance} (S : Schedule I)

def Pending (z : ℕ) (a : Label) := Valid I a ∧ S.t a ≤ z ∧
  ∃ b, Valid I b ∧ precedes I a b ∧ b ≠ .collector ∧ z < S.t b

private lemma boundary_stage {j u : ℕ} (hu : u < stages I) (e : u = j*nameLength I) :
    S.t (.boundary j) < S.t (.stage u false) := by
  have hj : j < items I := (Nat.lt_of_mul_lt_mul_right (e ▸ hu : j*nameLength I < items I*nameLength I))
  exact S.lt (a := .boundary j) (b := .stage u false) hj.le hu e

private lemma stage_deadline {z u : ℕ} {c : Bool} (p : Pending S z (.stage u c)) (hu : u+1 < stages I) :
    z < S.t (.stage (u+1) false) := by
  obtain ⟨valid,before,b,hb,h,other,late⟩ := p
  apply lt_of_lt_of_le late
  cases c <;> cases b <;> (repeat' cases_type Bool) <;> simp only [precedes] at h <;> try contradiction
  all_goals first
    | exact (boundary_stage S hu h).le
    | obtain ⟨rfl,_⟩ := h; exact le_rfl
    | apply le_of_lt; apply lt_trans _ (stage_step S hu); apply S.lt hb (by change _ < _; omega); exact h

private lemma stage_started {z v : ℕ} {c : Bool} (p : Pending S z (.stage v c)) : S.t (.stage v false) ≤ z := by
  cases c
  · exact p.2.1
  · exact (stage_duration S p.1).le.trans p.2.1

private lemma name_started {z v r : ℕ} {c : Bool} (p : Pending S z (.name v r c)) (pos : 0 < v) :
    S.t (.stage (v-1) false) ≤ z := by
  have hv := p.1.1; have hr := p.1.2
  have st := S.lt (a := .stage (v-1) false) (b := .name v r false) (by change _ < _; omega) ⟨hv,hr⟩ (by change _ = _+1; omega)
  cases c
  · exact st.le.trans p.2.1
  · exact st.le.trans ((S.lt (a := .name v r false) (b := .name v r true) ⟨hv,hr⟩ ⟨hv,hr⟩ (.inl ⟨rfl,rfl⟩)).le.trans p.2.1)

private lemma name_deadline {z u r : ℕ} {c : Bool} (p : Pending S z (.name u r c)) (hu : u+1 < stages I) :
    z < S.t (.stage (u+1) false) := by
  obtain ⟨⟨valid,hr⟩,before,b,hb,h,other,late⟩ := p
  apply lt_of_lt_of_le late
  cases c <;> cases b <;> (repeat' cases_type Bool) <;> simp only [precedes] at h <;> try contradiction
  all_goals try (exfalso; omega)
  case false.stage.true => rename_i v; simp at h; rw [h]; exact (before_stage S (by omega) (by omega)).le
  case true.stage.true => simp at h; subst u; exact (stage_step S hu).le
  case false.name.true =>
    rename_i v s
    have le : v ≤ u := by rcases h with h | h <;> omega
    have a := S.lt (a := .name v s true) (b := .stage v true) hb (by change _ < _; omega) rfl
    exact (a.trans (before_stage S (by omega) hu)).le
  case false.boundary =>
    obtain ⟨rfl,rfl⟩ := h
    exact (boundary_stage S (u := 0) (by omega) (by simp)).le.trans (begin_mono S (by omega) hu)

private lemma stage_near {z u v : ℕ} {c e : Bool} (a : Pending S z (.stage u c)) (b : Pending S z (.stage v e)) : v < u+3 := by
  by_contra! far; have hv : v < stages I := b.1
  have x := stage_deadline S a (by omega)
  exact (x.trans_le ((begin_mono S (by omega) hv).trans (stage_started S b))).false

private lemma name_near {z u v r s : ℕ} {c e : Bool} (a : Pending S z (.name u r c)) (b : Pending S z (.name v s e)) : v < u+3 := by
  by_contra! far; have hv := b.1.1
  have x := name_deadline S a (by omega)
  exact (x.trans_le ((begin_mono S (v := v-1) (by omega) (by omega)).trans (name_started S b (by omega)))).false

private lemma slot_started {z v : ℕ} {c : Bool} (p : Pending S z (.slot v c)) : S.t (.slot v false) ≤ z := by
  cases c
  · exact p.2.1
  · exact (S.lt (a := .slot v false) (b := .slot v true) p.1 p.1 (.inl rfl)).le.trans p.2.1

private lemma slot_deadline {z v : ℕ} {c : Bool} (p : Pending S z (.slot v c)) (pos : v ≠ 0) (room : v+3 < slots I) :
    z < S.t (.slot (v+3) false) := by
  obtain ⟨valid,before,b,hb,h,other,late⟩ := p; apply lt_of_lt_of_le late
  cases c <;> cases b <;> (repeat' cases_type Bool) <;> simp only [precedes] at h <;> try contradiction
  all_goals try (exfalso; omega)
  case false.slot.true => rename_i w; apply (slots_separated S (by rcases h with h | h <;> omega) room).le
  case true.slot.false => exact opens_mono S (by omega) room
  case false.boundary =>
    rename_i j; rcases h with h | h
    · exact False.elim (pos h.1)
    · have mid : binBoundary I j (v-1+1) := by rwa [Nat.sub_add_cancel (by omega : 1 ≤ v)]
      have arc := S.lt (a := .boundary j) (b := .slot (v-1) true) hb (by change _ < _; omega) (.inr mid)
      exact (arc.trans (slots_separated S (by omega) room)).le

private lemma slot_near {z v w : ℕ} {c e : Bool} (a : Pending S z (.slot v c)) (b : Pending S z (.slot w e)) (pos : v ≠ 0) : w < v+4 := by
  by_contra! far; have hw : w < slots I := b.1
  have x := slot_deadline S a pos (by omega)
  exact (x.trans_le ((opens_mono S (by omega) hw).trans (slot_started S b))).false

private lemma boundary_deadline {z j : ℕ} (p : Pending S z (.boundary j)) (pos : 0 < j) (room : j+3 < items I) :
    z < S.t (.boundary (j+3)) := by
  obtain ⟨valid,before,v,hv,h,other,late⟩ := p; apply lt_of_lt_of_le late
  cases v <;> (repeat' cases_type Bool) <;> simp only [precedes] at h <;> try contradiction
  all_goals try (exfalso; omega)
  case stage.false =>
    rename_i u; have hh := name_pos I
    have wr := stage_window S (j := j) (u := u) (by omega) (by omega) (by rw [Nat.add_mul,one_mul]; omega)
    exact (stage_duration S hv).le.trans (wr.2.le.trans (boundary_mono S (by omega) room.le))
  case slot.true =>
    rename_i w; rcases h with h | ⟨_,_,div,cut⟩
    · exfalso; omega
    let k := 2*((j+3)/3)*I.b
    have d : (j+3)/3 = j/3+1 := by omega
    have kb : k < slots I := by
      have jlt : (j+3)/3 < I.m := by dsimp [items] at room; omega
      have := Nat.mul_lt_mul_of_pos_right (show 2*((j+3)/3) < 2*I.m by omega) (capacity_pos I)
      exact this
    have dist : w+2 ≤ k := by dsimp [k]; rw [d,Nat.mul_add,Nat.mul_one,Nat.add_mul]; have := capacity_pos I; omega
    have edge := S.lt (a := .slot k false) (b := .boundary (j+3)) kb room.le (.inr ⟨by omega,room,by omega,rfl⟩)
    exact ((slots_separated S dist kb).trans edge).le

private lemma boundary_near {z j k : ℕ} (a : Pending S z (.boundary j)) (b : Pending S z (.boundary k))
    (pos : 0 < j) (tail : k < items I) : k < j+3 := by
  by_contra! far
  exact ((boundary_deadline S a pos (by omega)).trans_le ((boundary_mono S far tail.le).trans b.2.1)).false

private lemma lock_pending {z i : ℕ} {c : Bool} (p : Pending S z (.item i c)) :
    live S z (.inl ⟨i,p.1⟩) := by
  obtain ⟨hi,early,b,hb,h,ne,late⟩ := p
  cases c <;> cases b <;> (repeat' cases_type Bool) <;> simp only [precedes] at h <;> try contradiction
  case false.item.true => subst i; exact ⟨early,late⟩
  case false.bit => obtain ⟨rfl,rfl⟩ := h; exact ⟨early,late.trans (bits_inside S hi hb.2).2⟩

private lemma bit_pending {z i k : ℕ} (p : Pending S z (.bit i k)) : live S z (.inl ⟨i,p.1.1⟩) := by
  obtain ⟨⟨hi,hk⟩,early,b,hb,h,_,late⟩ := p
  refine ⟨(bits_inside S hi hk).1.le.trans early,?_⟩
  cases b <;> (repeat' cases_type Bool) <;> simp only [precedes] at h <;> try contradiction
  case bit => obtain ⟨rfl,_⟩ := h; exact late.trans (bits_inside S hi hb.2).2
  case letter => obtain ⟨rfl,_,_⟩ := h; exact late.trans (letters_inside S hi hb.2).2

private lemma letter_pending {z i k : ℕ} (p : Pending S z (.letter i k)) : live S z (.inl ⟨i,p.1.1⟩) := by
  obtain ⟨⟨hi,hk⟩,early,b,hb,h,_,late⟩ := p
  refine ⟨(letters_inside S hi hk).1.le.trans early,?_⟩
  cases b <;> (repeat' cases_type Bool) <;> simp only [precedes] at h <;> try contradiction
  case item.true => obtain ⟨rfl,_⟩ := h; exact late
  case letter => obtain ⟨rfl,_⟩ := h; exact late.trans (letters_inside S hi hb.2).2

private lemma bit_unique {z i k l : ℕ} (a : Pending S z (.bit i k)) (b : Pending S z (.bit i l)) : k = l := by
  have le {k l : ℕ} (a : Pending S z (.bit i k)) (b : Pending S z (.bit i l)) : l ≤ k := by
    by_contra! lt; obtain ⟨⟨hi,hk⟩,_,y,hy,h,_,late⟩ := a; have hl := b.1.2
    cases y <;> (repeat' cases_type Bool) <;> simp only [precedes] at h <;> try contradiction
    case bit => obtain ⟨rfl,rfl⟩ := h; exact (late.trans_le ((bit_mono S hi lt hl).trans b.2.1)).false
    case letter => omega
  exact Nat.le_antisymm (le b a) (le a b)

private lemma letter_unique {z i k l : ℕ} (a : Pending S z (.letter i k)) (b : Pending S z (.letter i l)) : k = l := by
  have le {k l : ℕ} (a : Pending S z (.letter i k)) (b : Pending S z (.letter i l)) : l ≤ k := by
    by_contra! lt; obtain ⟨⟨hi,hk⟩,_,y,hy,h,_,late⟩ := a; have hl := b.1.2
    cases y <;> (repeat' cases_type Bool) <;> simp only [precedes] at h <;> try contradiction
    case item.true => omega
    case letter => obtain ⟨rfl,rfl⟩ := h; exact (late.trans_le ((letter_mono S hi lt hl).trans b.2.1)).false
  exact Nat.le_antisymm (le b a) (le a b)

inductive Bucket where
  | neutral (i : Fin 4)
  | stage (i : Fin 3) (c : Bool)
  | name (i : Fin 3) (r : Fin 4) (c : Bool)
  | slot (i : Option (Fin 4)) (c : Bool)
  | boundary (i : Bool ⊕ Fin 3)
  | item (c : Bool)
  | bit | letter
  deriving DecidableEq, Fintype

private def sizeKey (i : ℕ) : Option (Fin 4) := if i = 0 then none else some ⟨i%4,by omega⟩
private def boundaryKey (I : Instance) (j : ℕ) : Bool ⊕ Fin 3 :=
  if j = 0 then .inl false else if j = items I then .inl true else .inr ⟨j%3,by omega⟩

private def key (I : Instance) : Label → Bucket
  | .entry => .neutral 0 | .exit => .neutral 1 | .gate => .neutral 2 | .collector => .neutral 3
  | .stage i c => .stage ⟨i%3,by omega⟩ c
  | .name i r c => .name ⟨i%3,by omega⟩ ⟨r%4,by omega⟩ c
  | .slot i c => .slot (sizeKey i) c
  | .boundary j => .boundary (boundaryKey I j)
  | .item _ c => .item c | .bit _ _ => .bit | .letter _ _ => .letter

private lemma key_injective {z : ℕ} {a b : Label} (pa : Pending S z a) (pb : Pending S z b)
    (e : key I a = key I b) : a = b := by
  cases a <;> cases b <;> simp [key] at e ⊢
  case stage.stage =>
    have := stage_near S pa pb; have := stage_near S pb pa; exact ⟨by omega,e.2⟩
  case name.name =>
    have := name_near S pa pb; have := name_near S pb pa
    have hr := pa.1.2; have hs := pb.1.2; exact ⟨by omega,by omega,e.2.2⟩
  case slot.slot =>
    obtain ⟨eq,c⟩ := e; refine ⟨?_,c⟩
    unfold sizeKey at eq; split_ifs at eq with h k k <;> simp_all only [Option.some.injEq,Fin.mk.injEq, reduceCtorEq]
    have := slot_near S pa pb h; have := slot_near S pb pa k; omega
  case boundary.boundary =>
    rename_i j k
    have spec (l : ℕ) : match boundaryKey I l with
      | .inl false => l = 0
      | .inl true => l = items I
      | .inr i => 0 < l ∧ l ≠ items I ∧ i.val = l%3 := by
      by_cases z₀ : l = 0
      · simp [boundaryKey,z₀]
      · by_cases n : l = items I <;> simp [boundaryKey,z₀,n,Nat.pos_of_ne_zero z₀,I.nonempty.ne']
    have x := spec j; rw [e] at x; have y := spec k
    cases h : boundaryKey I k with
    | inl flag => cases flag <;> rw [h] at x y <;> exact x.trans y.symm
    | inr rem =>
      rw [h] at x y
      have a := boundary_near S pa pb x.1 (lt_of_le_of_ne pb.1 y.2.1)
      have b := boundary_near S pb pa y.1 (lt_of_le_of_ne pa.1 x.2.1)
      have eq := x.2.2.symm.trans y.2.2; omega
  case item.item => exact ⟨congrArg Fin.val (only_lock S (lock_pending S pa) (lock_pending S pb)),e⟩
  case bit.bit =>
    have eq := congrArg Fin.val (only_lock S (bit_pending S pa) (bit_pending S pb))
    obtain rfl := eq; exact ⟨rfl,bit_unique S pa pb⟩
  case letter.letter =>
    have eq := congrArg Fin.val (only_lock S (letter_pending S pa) (letter_pending S pb))
    obtain rfl := eq; exact ⟨rfl,letter_unique S pa pb⟩

theorem frontier_bound (f : (template I).Event → ℕ) (legal : (template I).Respects f)
    (success : (template I).Succeeds f) (z : ℕ) : (template I).frontier f z ≤ Fintype.card Bucket := by
  classical
  let C := ofClock I f legal success
  have read (v : (template I).Event) : C.t (tag I v) = f v := by simp [C,ofClock,tag_valid,eventOf_tag]
  unfold Template.frontier
  let A := Finset.univ.filter (fun u => f u ≤ z ∧ ∃ v, z < f v ∧ v ≠ Sum.inl (template I).collector ∧ (template I).arc u v)
  have pending {u : (template I).Event} (hu : u ∈ A) : Pending C z (tag I u) := by
    obtain ⟨before,v,after,ne,arc⟩ := (Finset.mem_filter.mp hu).2
    refine ⟨tag_valid I u,(read u).symm ▸ before,tag I v,tag_valid I v,arc,?_,(read v).symm ▸ after⟩
    intro e; exact ne (tag_injective I (a₂ := .inl (template I).collector) e)
  change A.card ≤ _; rw [← Finset.card_univ]
  apply Finset.card_le_card_of_injOn (key I ∘ tag I) (fun _ _ => Finset.mem_univ _)
  intro a ha b hb eq; exact tag_injective I (key_injective C (pending ha) (pending hb) eq)

theorem load_bound (f : (template I).Event → ℕ) (legal : (template I).Respects f)
    (success : (template I).Succeeds f) (z : ℕ) : (template I).count (f ∘ Sum.inl) z (fun _ => True) ≤ 11 := by
  classical
  let C := ofClock I f legal success
  have read (v : (template I).Event) : C.t (tag I v) = f v := by simp [C,ofClock,tag_valid,eventOf_tag]
  have eq : ∀ i : Blocker I, live C z i ↔ (template I).Active (f ∘ Sum.inl) i z := by
    intro i
    have a := read (.inl ((template I).opening i)); have b := read (.inl ((template I).closing i))
    change C.t (endpoint i false) = _ at a; change C.t (endpoint i true) = _ at b
    unfold live; rw [a,b]; rfl
  unfold Template.count
  apply live_bound C z
  intro i h; exact (eq i).mpr h.1

end Lax833301Proofs.Frontier
