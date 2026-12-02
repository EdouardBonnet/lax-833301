import Lax833301Proofs.Calendar
import Lax833301Proofs.Frontier

namespace Lax833301Proofs.BaseCompleteness

open Lax833301 Lax833301.ThreePartition Lax833301.Tracks Lax833301.Schedules
open Lax833301Proofs.TrackStructure Lax833301Proofs.Placement Lax833301Proofs.Frontier

/-- Break ties with all fixed events before all probes. This preserves an
inactive blocker at a probe even when its closing coincides with the probe. -/
private lemma serialize (T : Template) (f : T.Event → ℕ) (inc : T.Respects f) (ok : T.Succeeds f) :
    ∃ g, Function.Injective g ∧ T.Respects g ∧ T.Succeeds g := by
  classical
  let N := Fintype.card T.Event
  let rank := Fintype.equivFin T.Event
  let key (e : T.Event) := (rank e).val + (match e with | .inl _ => 0 | .inr _ => N)
  let stride := 2*N+1
  let g (e : T.Event) := f e * stride + key e
  have bound (e : T.Event) : key e < stride := by
    have h : (rank e).val < N := (rank e).isLt
    cases e <;> dsimp [key,stride] at * <;> omega
  have lifts {a b : T.Event} (h : f a < f b) : g a < g b := by
    have hh := Nat.mul_le_mul_right stride h; rw [Nat.succ_mul] at hh
    have := bound a; dsimp [g]; omega
  have tied (u : T.Fixed) (v : T.Probe) (h : f (.inl u) ≤ f (.inr v)) : g (.inl u) < g (.inr v) := by
    apply Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_right _ h)
    have h₁ : (rank (.inl u)).val < N := (rank (.inl u)).isLt; dsimp [key]; omega
  refine ⟨g,?_,fun u v h => lifts (inc u v h),?_⟩
  · intro a b eq
    have fe : f a = f b := by rcases lt_trichotomy (f a) (f b) with h | h | h; exact False.elim ((lifts h).ne eq); exact h; exact False.elim ((lifts h).ne eq.symm)
    have ke : key a = key b := by change f a*stride+key a = f b*stride+key b at eq; rwa [fe,Nat.add_left_cancel_iff] at eq
    apply rank.injective; apply Fin.ext
    have ha : (rank a).val < N := (rank a).isLt; have hb : (rank b).val < N := (rank b).isLt
    cases a <;> cases b <;> dsimp [key] at ke <;> omega
  · intro p i he h; apply ok p i he
    exact ⟨le_of_not_gt (fun bad => h.1.not_gt (lifts bad)),lt_of_not_ge (fun bad => h.2.not_ge (tied _ _ bad).le)⟩

private lemma spans (I : Instance) (g : (template I).Event → ℕ) (inc : (template I).Respects g) :
    ∀ e, g (.inl (template I).entry) ≤ g e ∧ g e ≤ g (.inl (template I).exit) := by
  classical
  letI : Nonempty (template I).Event := ⟨.inl (template I).entry⟩
  obtain ⟨lo,_,a⟩ := Finset.exists_min_image Finset.univ g Finset.univ_nonempty
  obtain ⟨hi,_,b⟩ := Finset.exists_max_image Finset.univ g Finset.univ_nonempty
  have head : lo = .inl (template I).entry := by
    by_contra he; obtain ⟨v,hv⟩ := has_pred I lo he; exact (a v (Finset.mem_univ _)).not_gt (inc _ _ hv)
  have tail : hi = .inl (template I).exit := by
    by_contra he; obtain ⟨v,hv⟩ := has_succ I hi he; exact (b v (Finset.mem_univ _)).not_gt (inc _ _ hv)
  subst lo; subst hi; exact fun e => ⟨a e (Finset.mem_univ _),b e (Finset.mem_univ _)⟩

/--
---
conclusion: Lax833301.BaseSchedule.pack
---
Order the three items of each bin in consecutive windows. Each name stage
offers its item's bit and the size slots offer its alternating word. The
resulting schedule has at most 11 active blockers. For arcs outside the
collector, the frontier injects into a fixed finite set of labels.
-/
theorem pack : ∃ B : ℕ, ∀ I : Instance, I.Positive → ∃ time, (template I).Good B time := by
  refine ⟨Fintype.card Bucket, fun I hi => ?_⟩
  let P := fromPartition hi
  let f := Calendar.time P ∘ tag I
  have inc : (template I).Respects f := fun u v h => Calendar.respects P (tag_valid I u) (tag_valid I v) h
  obtain ⟨g,inj,legal,success⟩ := serialize (template I) f inc (Calendar.succeeds P)
  exact ⟨g,legal,inj,spans I g legal,success,load_bound g legal success,frontier_bound g legal success⟩

end Lax833301Proofs.BaseCompleteness
