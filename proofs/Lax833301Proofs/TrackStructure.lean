import Lax833301.Tracks
import Mathlib.Tactic

namespace Lax833301Proofs.TrackStructure

open Lax833301 Lax833301.ThreePartition Lax833301.Tracks Lax833301.Schedules

variable (I : Instance)

lemma items_pos : 0 < items I := by have := I.nonempty; dsimp [items]; omega
lemma name_pos : 0 < nameLength I := Nat.clog_pos (by decide) (by have := I.nonempty; dsimp [items]; omega)
lemma capacity_pos : 0 < I.b := by have := I.small ⟨0,items_pos I⟩; omega
lemma slots_pos : 0 < slots I := by have := I.nonempty; have := capacity_pos I; dsimp [slots]; positivity
lemma weight_pos {i : ℕ} (hi : i < items I) : 0 < itemSize I i := by
  have := I.large ⟨i,hi⟩; simp [itemSize,hi]; omega

abbrev tag : (template I).Event → Label := Sum.elim fixedLabel probeLabel

def Valid : Label → Prop
  | .entry | .exit | .gate | .collector => True
  | .stage u _ => u < stages I
  | .item i _ => i < items I
  | .name u r _ => u ≤ stages I ∧ r < 4
  | .slot v _ => v < slots I
  | .boundary j => j ≤ items I
  | .bit i u => i < items I ∧ u < nameLength I
  | .letter i v => i < items I ∧ v < 2*itemSize I i

def eventOf : (l : Label) → Valid I l → (template I).Event
  | .entry, _ => .inl (.inl 0)
  | .exit, _ => .inl (.inl 1)
  | .gate, _ => .inl (.inl 2)
  | .collector, _ => .inl (.inl 3)
  | .stage u c,h => .inl (.inr (.inl (⟨u,h⟩,c)))
  | .item i c,h => .inl (.inr (.inr (.inl ⟨i,h⟩,c)))
  | .name u r c,h => .inl (.inr (.inr (.inr (.inl (⟨u,Nat.lt_succ_of_le h.1⟩,⟨r,h.2⟩)),c)))
  | .slot v c,h => .inl (.inr (.inr (.inr (.inr ⟨v,h⟩),c)))
  | .boundary j,h => .inr (.inl ⟨j,Nat.lt_succ_of_le h⟩)
  | .bit i u,h => .inr (.inr (.inl (⟨i,h.1⟩,⟨u,h.2⟩)))
  | .letter i v,h => .inr (.inr (.inr ⟨⟨i,h.1⟩,⟨v,by simpa [itemSize,h.1] using h.2⟩⟩))

@[simp] theorem tag_eventOf (l : Label) (h : Valid I l) : tag I (eventOf I l h) = l := by cases l <;> rfl

theorem tag_valid (e : (template I).Event) : Valid I (tag I e) := by
  rcases e with (j | (⟨u,c⟩ | ⟨i,c⟩)) | (j | (⟨i,u⟩ | ⟨i,v⟩))
  · fin_cases j <;> trivial
  · exact u.isLt
  · rcases i with i | (⟨u,r⟩ | v)
    · exact i.isLt
    · exact ⟨Nat.le_of_lt_succ u.isLt,r.isLt⟩
    · exact v.isLt
  · exact Nat.le_of_lt_succ j.isLt
  · exact ⟨i.isLt,u.isLt⟩
  · exact ⟨i.isLt,by simpa [itemSize,i.isLt] using v.isLt⟩

@[simp] theorem eventOf_tag (e : (template I).Event) : eventOf I (tag I e) (tag_valid I e) = e := by
  rcases e with (j | (⟨u,c⟩ | ⟨i,c⟩)) | (j | (⟨i,u⟩ | ⟨i,v⟩))
  · fin_cases j <;> rfl
  · rfl
  · rcases i with i | (⟨u,r⟩ | v) <;> rfl
  all_goals rfl

theorem tag_injective : Function.Injective (tag I) := by
  intro x y h
  rw [← eventOf_tag I x, ← eventOf_tag I y]; congr

set_option maxHeartbeats 2500000 in
private lemma raw_asymm (a b : Label) (h : precedes I a b) : ¬ precedes I b a := by
  intro back
  cases a <;> cases b <;> (repeat' cases_type Bool) <;> simp only [precedes] at h back <;> first | contradiction | omega

lemma asymm {x y : (template I).Event} (h : (template I).arc x y) : ¬ (template I).arc y x :=
  raw_asymm I _ _ h

private theorem stage_div_bound {u : ℕ} (hu : u ≤ stages I) : u / nameLength I ≤ items I := by
  have h := Nat.div_le_div_right (c := nameLength I) hu
  simpa [stages, Nat.mul_div_cancel _ (name_pos I)] using h

private theorem mul_div_of_dvd {u : ℕ} (h : u % nameLength I = 0) : u / nameLength I * nameLength I = u := by
  have := Nat.div_add_mod u (nameLength I); rw [h, Nat.add_zero, Nat.mul_comm] at this; exact this

private def HasIn (l : Label) := ∃ a, Valid I a ∧ precedes I a l
private def HasOut (l : Label) := ∃ b, Valid I b ∧ precedes I l b

private theorem incoming (l : Label) (hl : Valid I l) (hne : l ≠ .entry) : HasIn I l := by
  have hn := slots_pos I; have hh := name_pos I; have hi := items_pos I
  cases l with
  | entry => contradiction
  | exit => exact ⟨.slot (slots I-1) true,by change _ < _; omega,by change _+1 = _; omega⟩
  | gate => exact ⟨.boundary 0,Nat.zero_le _,rfl⟩
  | collector => exact ⟨.item 0 true,hi,trivial⟩
  | stage u c =>
    change u < stages I at hl
    cases c
    · by_cases hd : u % nameLength I = 0
      · exact ⟨.boundary (u/nameLength I),stage_div_bound I hl.le,(mul_div_of_dvd I hd).symm⟩
      · exact ⟨.stage (u-1) true,by change _ < _; omega,by change _ = _+1 ∧ _; exact ⟨by cases u <;> simp_all,hd⟩⟩
    · exact ⟨.name u 0 true,⟨hl.le,by decide⟩,rfl⟩
  | item i c => cases c with
    | false => exact ⟨.gate,trivial,trivial⟩
    | true => exact ⟨.item i false,hl,rfl⟩
  | name u r c =>
    obtain ⟨hu,hr⟩ := hl
    cases c
    · cases u with
      | zero => exact ⟨.entry,trivial,rfl⟩
      | succ u => exact ⟨.stage u false,hu,rfl⟩
    · exact ⟨.name u r false,⟨hu,hr⟩,.inl ⟨rfl,rfl⟩⟩
  | slot v c =>
    change v < slots I at hl
    cases c
    · cases v with
      | zero => exact ⟨.entry,trivial,rfl⟩
      | succ v => cases v with
        | zero => exact ⟨.slot 0 false,hn,⟨rfl,rfl⟩⟩
        | succ v => exact ⟨.slot v true,by change _ < _; omega,rfl⟩
    · exact ⟨.slot v false,hl,.inl rfl⟩
  | boundary j =>
    change j ≤ items I at hl
    cases j with
    | zero => exact ⟨.slot 0 false,hn,.inl ⟨rfl,rfl⟩⟩
    | succ j =>
      have bound := Nat.mul_le_mul_right (nameLength I) hl
      have pos : 0 < (j+1)*nameLength I := Nat.mul_pos (by omega) hh
      exact ⟨.stage ((j+1)*nameLength I-1) true,by change _ < items I*_; omega,by change _+1 = _; omega⟩
  | bit i u =>
    obtain ⟨h₁,h₂⟩ := hl
    cases u with
    | zero => exact ⟨.item i false,h₁,⟨rfl,rfl⟩⟩
    | succ u => exact ⟨.bit i u,⟨h₁,by omega⟩,⟨rfl,rfl⟩⟩
  | letter i v =>
    obtain ⟨h₁,h₂⟩ := hl
    cases v with
    | zero => exact ⟨.bit i (nameLength I-1),⟨h₁,by omega⟩,⟨rfl,by omega,rfl⟩⟩
    | succ v => exact ⟨.letter i v,⟨h₁,by omega⟩,⟨rfl,rfl⟩⟩

private theorem outgoing (l : Label) (hl : Valid I l) (hne : l ≠ .exit) : HasOut I l := by
  have hn := slots_pos I; have hh := name_pos I; have hi := items_pos I
  cases l with
  | entry => exact ⟨.slot 0 false,hn,rfl⟩
  | exit => contradiction
  | gate => exact ⟨.item 0 false,hi,trivial⟩
  | collector => exact ⟨.boundary (items I),le_rfl,rfl⟩
  | stage u c =>
    change u < stages I at hl; cases c
    · exact ⟨.name u 0 true,⟨hl.le,by decide⟩,rfl⟩
    · by_cases hd : (u+1) % nameLength I = 0
      · exact ⟨.boundary ((u+1)/nameLength I),stage_div_bound I hl,(mul_div_of_dvd I hd).symm⟩
      · have ne : u+1 ≠ stages I := by intro e; apply hd; rw [e]; exact Nat.mul_mod_left _ _
        exact ⟨.stage (u+1) false,by change _ < _; omega,⟨rfl,hd⟩⟩
  | item i c => cases c with
    | false => exact ⟨.item i true,hl,rfl⟩
    | true => exact ⟨.collector,trivial,trivial⟩
  | name u r c =>
    obtain ⟨hu,hr⟩ := hl; cases c
    · exact ⟨.name u r true,⟨hu,hr⟩,.inl ⟨rfl,rfl⟩⟩
    · by_cases h : u = stages I
      · exact ⟨.exit,trivial,h⟩
      · exact ⟨.stage u true,by change _ < _; omega,rfl⟩
  | slot v c =>
    change v < slots I at hl; cases c
    · exact ⟨.slot v true,hl,.inl rfl⟩
    · by_cases last : v+1 = slots I
      · exact ⟨.exit,trivial,last⟩
      by_cases penult : v+2 = slots I
      · exact ⟨.slot (v+1) true,by change _ < _; omega,⟨rfl,penult⟩⟩
      · exact ⟨.slot (v+2) false,by change _ < _; omega,rfl⟩
  | boundary j =>
    change j ≤ items I at hl; by_cases h : j = items I
    · exact ⟨.slot (slots I-1) true,by change _ < _; omega,.inl ⟨h,by omega⟩⟩
    · exact ⟨.stage (j*nameLength I) false,Nat.mul_lt_mul_of_pos_right (by omega) hh,rfl⟩
  | bit i u =>
    obtain ⟨h₁,h₂⟩ := hl; by_cases h : u+1 = nameLength I
    · have := weight_pos I h₁
      exact ⟨.letter i 0,⟨h₁,by omega⟩,⟨rfl,h,rfl⟩⟩
    · exact ⟨.bit i (u+1),⟨h₁,by omega⟩,⟨rfl,rfl⟩⟩
  | letter i v =>
    obtain ⟨h₁,h₂⟩ := hl; by_cases h : v+1 = 2*itemSize I i
    · exact ⟨.item i true,h₁,⟨rfl,h⟩⟩
    · exact ⟨.letter i (v+1),⟨h₁,by omega⟩,⟨rfl,rfl⟩⟩

theorem has_pred (e : (template I).Event) (hne : e ≠ .inl (template I).entry) : ∃ v, (template I).arc v e := by
  obtain ⟨a,ha,h⟩ := incoming I _ (tag_valid I e) (fun h => hne (tag_injective I (a₂ := .inl (template I).entry) h))
  exact ⟨eventOf I a ha,by change precedes I (tag I (eventOf I a ha)) _; rwa [tag_eventOf]⟩

theorem has_succ (e : (template I).Event) (hne : e ≠ .inl (template I).exit) : ∃ v, (template I).arc e v := by
  obtain ⟨a,ha,h⟩ := outgoing I _ (tag_valid I e) (fun h => hne (tag_injective I (a₂ := .inl (template I).exit) h))
  exact ⟨eventOf I a ha,by change precedes I _ (tag I (eventOf I a ha)); rwa [tag_eventOf]⟩

end Lax833301Proofs.TrackStructure
