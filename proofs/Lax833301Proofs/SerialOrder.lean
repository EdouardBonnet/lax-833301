import Lax833301.SerialOrder
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

namespace Lax833301Proofs.SerialOrder

open Lax833301.Schedules Lax833301.Expansion Lax833301.SerialOrder

private theorem digit_lt (T : Template) (time : T.Event → ℕ) (e : T.Event) :
    time e < radix T time := by
  have h := Finset.single_le_sum (f := time) (fun x _ => Nat.zero_le (time x)) (Finset.mem_univ e)
  unfold radix
  omega

private theorem len_pos (T : Template) (time : T.Event → ℕ) (d : ℕ) : 0 < length T time d := by
  unfold length radix
  positivity

private theorem in_block (T : Template) (time : T.Event → ℕ) (d a : ℕ) (v : Event T d) :
    a ≤ run T time d a v ∧ run T time d a v < a + length T time d := by
  induction d generalizing a with
  | zero =>
    change Bool at v
    cases v
    · simp [run,length,radix]
    · simp [run,length,radix]
      omega
  | succ d ih =>
    let L := length T time d
    have hL : 0 < L := len_pos T time d
    have width : length T time (d+1) = radix T time * L := by simp [length,L,pow_succ, Nat.mul_comm]
    have step (e : T.Event) : time e * L + L ≤ radix T time * L := by
      simpa only [Nat.succ_mul] using Nat.mul_le_mul_right L (digit_lt T time e)
    rw [width]
    cases v with
    | inl u =>
      change a ≤ a + time (.inl u)*L ∧ a + time (.inl u)*L < _
      have := step (.inl u)
      omega
    | inr v =>
      obtain ⟨p,v⟩ := v
      have inside := ih (a+time (.inr p)*L) v
      refine ⟨(Nat.le_add_right _ _).trans inside.1, inside.2.trans_le ?_⟩
      exact (Nat.add_assoc _ _ _).le.trans (Nat.add_le_add_left (step (.inr p)) a)

private theorem legal_run (T : Template) {B : ℕ} (time : T.Event → ℕ)
    (good : T.Good B time) (d a : ℕ) : Legal T d (run T time d a) := by
  induction d generalizing a with
  | zero => show a < a+1; omega
  | succ d ih =>
    let L := length T time d
    have pos : 0 < L := len_pos T time d
    let start (u : T.Event) := a + time u * L
    have port_bound (u : T.Event) (e : Bool) :
        start u ≤ run T time (d+1) a (port T d u e) ∧
        run T time (d+1) a (port T d u e) < start u + L := by
      cases u with
      | inl v => exact ⟨le_rfl, Nat.lt_add_of_pos_right pos⟩
      | inr p => exact in_block T time d _ _
    have apart {u v : T.Event} (h : time u < time v) : start u + L ≤ start v := by
      have bound := Nat.mul_le_mul_right L h
      dsimp [start]
      rw [Nat.succ_mul] at bound
      omega
    refine ⟨fun p => ih _, fun u v huv =>
      ((port_bound u true).2.trans_le (apart (good.respects u v huv))).trans_le (port_bound v false).1, ?_⟩
    intro e
    change start (.inl T.entry) ≤ _ ∧ _ ≤ start (.inl T.exit)
    cases e with
    | inl u =>
      obtain ⟨lo,hi⟩ := good.spanned (.inl u)
      exact ⟨Nat.add_le_add_left (Nat.mul_le_mul_right L lo) a,
        Nat.add_le_add_left (Nat.mul_le_mul_right L hi) a⟩
    | inr v =>
      obtain ⟨p,v⟩ := v
      obtain ⟨lo,hi⟩ := good.spanned (.inr p)
      have strict : time (.inr p) < time (.inl T.exit) :=
        lt_of_le_of_ne hi (fun e => by cases good.injective e)
      have h := in_block T time d (start (.inr p)) v
      exact ⟨(Nat.add_le_add_left (Nat.mul_le_mul_right L lo) a).trans h.1,
        h.2.le.trans (apart strict)⟩

private theorem count_zero (T : Template) (f : T.Fixed → ℕ) (z : ℕ) (keep : T.Blocker → Prop)
    (h : ∀ i, keep i → ¬ T.Active f i z) : T.count f z keep = 0 := by
  classical
  simp only [Template.count, Finset.card_eq_zero, Finset.filter_eq_empty_iff, Finset.mem_univ,
    true_implies, not_and]
  intro i active yes
  exact h i yes active

private theorem quiet (T : Template) (d : ℕ) (f : Clock T d) (z : ℕ)
    (h : (∀ v, z < f v) ∨ (∀ v, f v ≤ z)) :
    (∀ q, load T d f z q = 0) ∧ total T d f z = 0 := by
  classical
  induction d with
  | zero =>
    have empty : ¬ (f false ≤ z ∧ z < f true) := by
      rcases h with h|h
      · exact fun e => Nat.not_le_of_lt (h false) e.1
      · exact fun e => Nat.not_lt_of_ge (h true) e.2
    simp [load,total,empty]
  | succ d ih =>
    have kids (p : T.Probe) := ih (child f p) (h.imp
      (fun lo v => lo (Sum.inr (p,v))) (fun hi v => hi (Sum.inr (p,v))))
    have root (keep : T.Blocker → Prop) : T.count (fun u => f (Sum.inl u)) z keep = 0 := by
      apply count_zero
      intro i _ active
      rcases h with h|h
      · exact Nat.not_le_of_lt (h (.inl (T.opening i))) active.1
      · exact Nat.not_lt_of_ge (h (.inl (T.closing i))) active.2
    exact ⟨fun (r,q) => by simp [load,root,fun p => (kids p).1 q], by simp [total,root,fun p => (kids p).2]⟩

private theorem load_run (T : Template) (B : ℕ) (time : T.Event → ℕ)
    (good : T.Good B time) (d a z : ℕ) :
    (∀ q, load T d (run T time d a) z q ≤ 11) ∧ total T d (run T time d a) z ≤ 11*d+1 := by
  classical
  induction d generalizing a with
  | zero => simp [load,total]; split <;> simp
  | succ d ih =>
    let L := length T time d
    have hL : 0 < L := len_pos T time d
    by_cases az : a ≤ z
    · let k := (z-a)/L
      have atCut (j : ℕ) : a+j*L ≤ z ↔ j ≤ k := by
        rw [Nat.le_div_iff_mul_le hL]
        omega
      have active (i : T.Blocker) :
          T.Active (fun u => run T time (d+1) a (.inl u)) i z ↔
          T.Active (time ∘ Sum.inl) i k := by
        change (_ ≤ z ∧ z < _) ↔ (_ ≤ k ∧ k < _)
        simp only [← Nat.not_le, ← atCut,run,Function.comp_apply,Sum.elim_inl,L]
      have root (keep : T.Blocker → Prop) :
          T.count (fun u => run T time (d+1) a (.inl u)) z keep =
          T.count (time ∘ Sum.inl) k keep := by simp only [Template.count,active]
      let start (p : T.Probe) := a+time (.inr p)*L
      have other (p : T.Probe) (hp : time (.inr p) ≠ k) :=
        quiet T d (run T time d (start p)) z (by
          rcases lt_or_gt_of_ne hp with below|above
          · right
            have hh := (atCut (time (.inr p)+1)).mpr below
            rw [Nat.add_mul,one_mul] at hh
            intro v
            have endB := (in_block T time d (start p) v).2
            exact endB.le.trans ((Nat.add_assoc _ _ _).le.trans hh)
          · left
            have begins : z < start p := lt_of_not_ge (fun h => Nat.not_le_of_lt above ((atCut _).mp h))
            exact fun v => begins.trans_le (in_block T time d (start p) v).1)
      have allRoot := good.load k
      have typed (r : Kind) : T.count (time ∘ Sum.inl) k (fun i => T.color i = r) ≤ 11 := by
        apply le_trans _ allRoot
        unfold Template.count
        apply Finset.card_le_card
        intro i h
        simp only [Finset.mem_filter,Finset.mem_univ,true_and,and_true] at h ⊢
        exact h.1
      by_cases present : ∃ p, time (.inr p) = k
      · obtain ⟨p,hp⟩ := present
        have absent {b : T.Probe} (ne : b ≠ p) : time (.inr b) ≠ k :=
          fun e => ne (Sum.inr.inj (good.injective (e.trans hp.symm)))
        have coord (r : Kind) (q : Coord d) :
            (∑ b : T.Probe, if T.test b = r then load T d (run T time d (start b)) z q else 0) =
            (if T.test p = r then load T d (run T time d (start p)) z q else 0) :=
          Finset.sum_eq_single_of_mem p (Finset.mem_univ _) (fun b _ ne => by simp [(other b (absent ne)).1])
        have tot : (∑ b : T.Probe, total T d (run T time d (start b)) z) =
            total T d (run T time d (start p)) z :=
          Finset.sum_eq_single_of_mem p (Finset.mem_univ _) (fun b _ ne => (other b (absent ne)).2)
        refine ⟨fun (r,q) => ?_, ?_⟩
        · change T.count _ _ _ + (∑ b, if T.test b = r then load T d (run T time d (start b)) z q else 0) ≤ 11
          rw [root,coord]
          split_ifs with eq
          · have zero := count_zero T (time ∘ Sum.inl) k (fun i => T.color i = r)
                (fun i col => hp ▸ good.succeeds p i (col.trans eq.symm))
            simpa only [zero,zero_add] using (show 0 + load T d (run T time d (start p)) z q ≤ 11 by simpa using (ih (start p)).1 q)
          · simpa using typed r
        · change T.count _ _ _ + (∑ b, total T d (run T time d (start b)) z) ≤ _
          rw [root,tot]
          have := (ih (start p)).2
          omega
      · have none (p : T.Probe) := other p (fun hp => present ⟨p,hp⟩)
        refine ⟨fun (r,q) => ?_, ?_⟩
        · change T.count _ _ _ + (∑ b, if T.test b = r then load T d (run T time d (start b)) z q else 0) ≤ 11
          simpa [root,fun p => (none p).1 q] using typed r
        · change T.count _ _ _ + (∑ b, total T d (run T time d (start b)) z) ≤ _
          simp only [root,fun p => (none p).2,Finset.sum_const_zero,add_zero]
          omega
    · have h := quiet T (d+1) (run T time (d+1) a) z
          (Or.inl fun v => (Nat.lt_of_not_ge az).trans_le (in_block T time (d+1) a v).1)
      exact ⟨fun q => by rw [h.1 q]; omega, by rw [h.2]; omega⟩

/--
---
conclusion: Lax833301.SerialOrder.bounds
---
Give each probe its own block of times. A cut meets at most one child block.
On its chosen coordinate the parent contributes zero, and outside that
coordinate the child contributes zero. Total load adds at most 11 per level.
-/
theorem bounds (T : Template) (B : ℕ) (time : T.Event → ℕ) (good : T.Good B time)
    (d : ℕ) : Legal T d (run T time d 0) ∧
      (∀ z q, load T d (run T time d 0) z q ≤ 11) ∧
      ∀ z, total T d (run T time d 0) z ≤ 11*d+1 :=
  ⟨legal_run T time good d 0, fun z => (load_run T B time good d 0 z).1,
    fun z => (load_run T B time good d 0 z).2⟩

end Lax833301Proofs.SerialOrder
