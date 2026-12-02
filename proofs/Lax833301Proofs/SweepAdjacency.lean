import Lax833301Proofs.SweepOrder

namespace Lax833301Proofs.SweepAdjacency

open Lax833301.Schedules Lax833301.Expansion Lax833301.Realization
open SerialWindows SweepOrder CutSequence Lax228581.TwinWidth
open Compression (fiber mark anchor)

variable {T : Template} {d t : ℕ} (O : OrderData T d)

inductive Pending (c : ℕ) : Vertex T d t → Prop
  | ordinary (u j x) : c < stamp O (fiber u j x) → Pending c (fiber u j x)
  | marker (i k x) : c < stamp O (mark i k x) → Pending c (mark i k x)

def Describes (c : ℕ) : Label T d t → Vertex T d t → Prop
  | .fixed q, v => v = .inr (.inl q)
  | .fresh u, v => v = u ∧ Pending O c v
  | .ordinary j out tag, v => ∃ u x, v = fiber u j x ∧ stamp O (fiber u j x) ≤ c ∧
      row O (hour T d t c) u = out ∧ pin O (hour T d t c) u = tag
  | .group tag, v => ∃ i k x, v = mark i k x ∧ stamp O (mark i k x) ≤ c ∧
      groupTag O (hour T d t c) i k = tag

lemma describes (c : ℕ) (v : Vertex T d t) : Describes O c (key O c v) v := by
  rcases v with ⟨u,j,x⟩|q|⟨i,k,x⟩
  · by_cases h : stamp O (fiber u j x) ≤ c
    · simp only [key,h,if_true]; exact ⟨u,x,rfl,h,rfl,rfl⟩
    · simp only [key,h,if_false]; exact ⟨rfl,.ordinary _ _ _ (by omega)⟩
  · rfl
  · by_cases h : stamp O (mark i k x) ≤ c
    · simp only [key,h,if_true]; exact ⟨i,k,x,rfl,h,rfl⟩
    · simp only [key,h,if_false]; exact ⟨rfl,.marker _ _ _ (by omega)⟩

lemma pending_key {c : ℕ} {v : Vertex T d t} (h : Pending O c v) : key O c v = .fresh v := by
  cases h with
  | ordinary _ _ _ h => simp [key,Nat.not_le_of_gt h]
  | marker _ _ _ h => simp [key,Nat.not_le_of_gt h]

lemma initial : Function.Injective (key O 0 (t := t)) := by
  intro x y eq
  have a := describes O 0 x; rw [eq] at a; have b := describes O 0 y
  cases h : key O 0 y with
  | fixed q => rw [h] at a b; exact a.trans b.symm
  | fresh v => rw [h] at a b; exact a.1.trans b.1.symm
  | ordinary j out p =>
    rw [h] at a; obtain ⟨u,x,_,lo,_⟩ := a; have := stamp_pos O (fiber u j x); omega
  | group g =>
    rw [h] at a; obtain ⟨i,k,x,_,lo,_⟩ := a; have := stamp_pos O (mark i k x); omega

lemma adj_attached {i : Interval T d} {u : Node T d} {k : Group t} {x b : Bits t} {j : Fin t}
    (h : (graph T d t).Adj (fiber u j x) (mark i k b)) : Attached u i := by
  cases u with
  | inl e => exact (show e = endpoint T d i false ∧ x k.1 = true by simpa [graph,SimpleGraph.fromRel_adj,edge] using h).1
  | inr l => exact (show i = l ∧ code k j = true by simpa [graph,SimpleGraph.fromRel_adj,edge] using h).1.symm

lemma marker_free (i l : Interval T d) (k m : Group t) (x y : Bits t) :
    ¬ (graph T d t).Adj (mark i k x) (mark l m y) := by simp [graph,SimpleGraph.fromRel_adj,edge]

lemma anchor_uses {q : Coord d} {j : Fin t} {i : Interval T d} {k : Group t} {x : Bits t}
    (h : (graph T d t).Adj (anchor q j) (mark i k x)) : uses T d i q :=
  (show uses T d i q ∧ x j = true by simpa [graph,SimpleGraph.fromRel_adj,edge] using h).1

private lemma marker_row (i : Interval T d) (k : Group t) (b b' : Bits t) (u : Node T d)
    (j : Fin t) (x : Bits t) :
    (graph T d t).Adj (mark i k b) (fiber u j x) ↔ (graph T d t).Adj (mark i k b') (fiber u j x) := by
  cases u <;> simp [graph,SimpleGraph.fromRel_adj,edge]

private lemma ordinary_row {u v : Node T d} (i j : Fin t) (x y : Bits t) {c : ℕ}
    (h : stamp O (fiber u i x) ≤ c) (p : c < stamp O (fiber v j y)) :
    (graph T d t).Adj (fiber u i x) (fiber v j y) ↔
      v ∈ row O (hour T d t c) u ∧ y i = true := by
  have reverse : ¬ nodeArc v u := fun e => (h.trans_lt p).asymm (arc_order O e j i y x)
  have ne : fiber u i x ≠ fiber v j y := fun e => (h.trans_lt p).ne (congrArg (stamp O) e)
  have time : hour T d t c ≤ nodeHour O v := later O p
  rw [mem_row]
  simp only [graph,SimpleGraph.fromRel_adj,edge,reverse,false_and,or_false,and_true,true_and,time]
  exact and_iff_right ne

private lemma retired_free {c : ℕ} {i : Interval T d} {k : Group t} {x y : Bits t} {u : Node T d} {j : Fin t}
    (old : groupTag O (hour T d t c) i k = none) (late : c < stamp O (fiber u j y)) :
    ¬ (graph T d t).Adj (mark i k x) (fiber u j y) := by
  intro e
  have hi := (attached_hours O (adj_attached e.symm)).2
  have low : hour T d t c ≤ nodeHour O u := later O late
  simp [groupTag,low.trans hi] at old

theorem uniform {c : ℕ} {x x' y : Vertex T d t} (eq : key O c x = key O c x')
    (future : Pending O c y) : (graph T d t).Adj x y ↔ (graph T d t).Adj x' y := by
  have a := describes O c x; rw [eq] at a; have b := describes O c x'
  cases h : key O c x' with
  | fixed q => rw [h] at a b; rw [show x=x' from a.trans b.symm]
  | fresh v => rw [h] at a b; rw [show x=x' from a.1.trans b.1.symm]
  | ordinary j out p =>
    rw [h] at a b
    obtain ⟨u,w,rfl,hu,rowa,_⟩ := a
    obtain ⟨v,w',rfl,hv,rowb,_⟩ := b
    cases future with
    | ordinary e l m late => rw [ordinary_row O _ _ _ _ hu late,ordinary_row O _ _ _ _ hv late,rowa,rowb]
    | marker i k m late =>
      have absent (v : Node T d) (w : Bits t) (past : stamp O (fiber v j w) ≤ c) :
          ¬ (graph T d t).Adj (fiber v j w) (mark i k m) :=
        fun e => (late.trans (marker_order O (adj_attached e) k m j w)).not_ge past
      simp [absent u w hu,absent v w' hv]
  | group g =>
    rw [h] at a b
    obtain ⟨i,k,w,rfl,_,a⟩ := a
    obtain ⟨l,m,w',rfl,_,b⟩ := b
    cases future with
    | marker _ _ _ _ => simp [marker_free]
    | ordinary u j y late =>
      cases g with
      | none => simp [retired_free O a late,retired_free O b late]
      | some pair =>
        have equal {i : Interval T d} {k : Group t} (h : groupTag O (hour T d t c) i k = some pair) : (i,k) = pair := by
          unfold groupTag at h; split at h <;> simp_all
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj ((equal a).trans (equal b).symm)
        exact marker_row _ _ _ _ _ _ _

theorem pending_homogeneous {c : ℕ} {r : Vertex T d t → Label T d t}
    (rg : Refines r (key O c)) (x y : Vertex T d t) (future : Pending O c y) :
    Homogeneous (graph T d t) (block r (r x)) (block r (r y)) := by
  classical
  have single {b : Vertex T d t} (mem : b ∈ block r (r y)) : b = y := by
    have h := describes O c b; rw [rg (mem_block.mp mem),pending_key O future] at h
    exact h.1
  by_cases e : (graph T d t).Adj x y
  · left; intro a ha b hb; rw [single hb]
    exact (uniform O (rg (mem_block.mp ha)) future).mpr e
  · right; intro a ha b hb; rw [single hb]
    exact fun h => e ((uniform O (rg (mem_block.mp ha)) future).mp h)

end Lax833301Proofs.SweepAdjacency
