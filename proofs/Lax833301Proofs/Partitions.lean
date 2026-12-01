import Lax228581Proofs.Main
import Lax833301.RedCounting
import Mathlib.Tactic

namespace Lax833301Proofs.Partitions

open Lax228581.TwinWidth Lax228581Proofs.Main Lax833301.RedCounting

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {w : ℕ}
variable (S : PartitionSequence G w)

noncomputable def part (z : ℕ) (v : V) : Finset V :=
  ((isPartitionFamily_clampedPartition S z).2.2 v).choose

lemma part_spec (z : ℕ) (v : V) :
    part S z v ∈ clampedPartition S z ∧ v ∈ part S z v :=
  ((isPartitionFamily_clampedPartition S z).2.2 v).choose_spec

lemma part_eq {z : ℕ} {v : V} {A : Finset V} (ha : A ∈ clampedPartition S z) (hv : v ∈ A) :
    part S z v = A := by
  by_contra h
  exact Finset.disjoint_left.mp ((isPartitionFamily_clampedPartition S z).2.1
    (part_spec S z v).1 ha h) (part_spec S z v).2 hv

lemma part_zero (v : V) : part S 0 v = {v} := by
  apply part_eq S _ (Finset.mem_singleton_self _)
  simp [clampedPartition, S.starts, singletonPartition]

private def mergeLabel (A B C : Finset V) := if C = A ∨ C = B then A ∪ B else C

private lemma step_labels (z : ℕ) (hz : z < S.stepCount) :
    ∃ A ∈ clampedPartition S z, ∃ B ∈ clampedPartition S z, A ≠ B ∧
      ∀ v, part S (z+1) v = mergeLabel A B (part S z v) := by
  obtain ⟨A,ha,B,hb,hab,step⟩ := S.step_merges z hz
  have hz' := clampedPartition_of_le S hz.le
  refine ⟨A,hz'.symm ▸ ha,B,hz'.symm ▸ hb,hab,?_⟩
  intro v
  obtain ⟨hm,hv⟩ := part_spec S z v
  rw [hz'] at hm
  unfold mergeLabel
  split
  · rename_i h
    apply part_eq S
    · rw [clampedPartition_of_le S (by omega),step]
      exact Finset.mem_insert_self _ _
    · rcases h with h | h <;> rw [h] at hv
      · exact Finset.mem_union_left _ hv
      · exact Finset.mem_union_right _ hv
  · rename_i h
    apply part_eq S _ hv
    rw [clampedPartition_of_le S (by omega),step]
    exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr
      ⟨fun e => h (.inr e),Finset.mem_erase.mpr ⟨fun e => h (.inl e),hm⟩⟩)

private lemma stopped {z : ℕ} (hz : S.stepCount ≤ z) (v : V) :
    part S (z+1) v = part S z v := by
  apply part_eq S _ (part_spec S z v).2
  have eqn : clampedPartition S (z+1) = clampedPartition S z := by
    simp only [clampedPartition]
    split <;> split <;> first | rfl | congr 1 <;> omega
  rw [eqn]; exact (part_spec S z v).1

lemma coarsens {a b : ℕ} (hab : a ≤ b) :
    ∃ f : Finset V → Finset V, ∀ v, part S b v = f (part S a v) := by
  induction b, hab using Nat.le_induction with
  | base => exact ⟨id, fun _ => rfl⟩
  | succ b _ ih =>
    obtain ⟨f,hf⟩ := ih
    by_cases h : b < S.stepCount
    · obtain ⟨A,_,B,_,_,hs⟩ := step_labels S b h
      exact ⟨mergeLabel A B ∘ f,fun v => (hs v).trans (congrArg _ (hf v))⟩
    · exact ⟨f,fun v => (stopped S (by omega) v).trans (hf v)⟩

variable {X : Type} [Fintype X]

noncomputable def hits (z : ℕ) (f : X → V) := Finset.univ.image (part S z ∘ f)

lemma hits_anti {a b : ℕ} (hab : a ≤ b) (f : X → V) :
    (hits S b f).card ≤ (hits S a f).card := by
  obtain ⟨g,hg⟩ := coarsens S hab
  have eqn : hits S b f = (hits S a f).image g := by
    simp only [hits, Finset.image_image]; congr 1; funext x; exact hg (f x)
  rw [eqn]; exact Finset.card_image_le

lemma hits_step (z : ℕ) (f : X → V) :
    (hits S z f).card ≤ (hits S (z+1) f).card + 1 := by
  classical
  by_cases h : z < S.stepCount
  · obtain ⟨A,ha,B,hb,hab,hs⟩ := step_labels S z h
    let recover (C : Finset V) := if C = A ∪ B then B else C
    suffices sub : hits S z f ⊆ insert A ((hits S (z+1) f).image recover) by
      exact (Finset.card_le_card sub).trans ((Finset.card_insert_le _ _).trans
        (Nat.add_le_add_right Finset.card_image_le 1))
    intro C hC
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hC
    change part S z (f x) ∈ _
    by_cases ha' : part S z (f x) = A
    · simp [ha']
    apply Finset.mem_insert_of_mem
    refine Finset.mem_image.mpr ⟨part S (z+1) (f x), Finset.mem_image_of_mem _ (Finset.mem_univ x), ?_⟩
    rw [hs]
    by_cases hb' : part S z (f x) = B
    · simp [recover, mergeLabel, hb']
    · have hne : part S z (f x) ≠ A ∪ B := by
        intro e
        obtain ⟨v,hv⟩ := (isPartitionFamily_clampedPartition S z).1 ha
        have h₁ := part_eq S ha hv
        have h₂ := part_eq S (part_spec S z (f x)).1 (e ▸ Finset.mem_union_left B hv)
        exact ha' (h₂.symm.trans h₁)
      simp [recover,mergeLabel,ha',hb',hne]
  · have e : hits S (z+1) f = hits S z f := by
      unfold hits; congr 1; funext x; exact stopped S (by omega) _
    rw [e]; omega

lemma hits_zero (f : X → V) (hf : Function.Injective f) :
    (hits S 0 f).card = Fintype.card X := by
  apply Finset.card_image_of_injective _
  intro x y e
  simpa [Function.comp_apply,part_zero,hf.eq_iff] using e

lemma hits_last (f : X → V) : (hits S S.stepCount f).card ≤ 1 := by
  apply le_trans _ S.ends
  apply Finset.card_le_card
  rintro _ hp
  obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hp
  simpa [clampedPartition] using (part_spec S S.stepCount (f x)).1

noncomputable def red (z : ℕ) (v : V) : Finset (Finset V) := by
  classical exact (clampedPartition S z).filter fun B => B ≠ part S z v ∧ ¬ Homogeneous G (part S z v) B

lemma red_bound (z : ℕ) (v : V) : (red S z v).card ≤ w := by
  classical
  have eqn : redDegree G (clampedPartition S z) (part S z v) = (red S z v).card := by
    unfold redDegree
    rw [← Set.ncard_coe_finset]; congr 1; ext; simp [red]
  rw [← eqn]
  have h := (part_spec S z v).1
  unfold clampedPartition at h ⊢
  by_cases hz : z ≤ S.stepCount <;> simp only [hz, if_true, if_false] at h ⊢ <;>
    exact S.redDegree_le _ (by omega) h

lemma red_of_mixed {z : ℕ} {u v a b : V} (huv : part S z u = part S z v)
    (hab : part S z b = part S z a) (hne : part S z a ≠ part S z u)
    (diff : G.Adj u a ↔ ¬ G.Adj v b) : part S z a ∈ red S z u := by
  classical
  refine Finset.mem_filter.mpr ⟨(part_spec S z a).1,hne,?_⟩
  have hv := (part_spec S z v).2; rw [← huv] at hv
  have hb := (part_spec S z b).2; rw [hab] at hb
  rintro (all | none)
  · exact (diff.mp (all _ (part_spec S z u).2 _ (part_spec S z a).2)) (all _ hv _ hb)
  · exact (none _ (part_spec S z u).2 _ (part_spec S z a).2) (diff.mpr (none _ hv _ hb))

lemma separated {z : ℕ} {u v : V} (same : part S z u = part S z v) (f : X → V)
    (diff : ∀ x, G.Adj u (f x) ↔ ¬ G.Adj v (f x)) : (hits S z f).card ≤ w+1 := by
  classical
  have sub : hits S z f ⊆ insert (part S z u) (red S z u) := by
    intro p hp
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hp
    by_cases he : part S z (f x) = part S z u
    · exact Finset.mem_insert.mpr (.inl he)
    · exact Finset.mem_insert_of_mem (red_of_mixed S same rfl he (diff x))
  exact (Finset.card_le_card sub).trans ((Finset.card_insert_le _ _).trans
    (Nat.add_le_add_right (red_bound S z u) 1))

end Lax833301Proofs.Partitions
