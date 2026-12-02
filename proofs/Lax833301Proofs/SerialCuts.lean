import Lax833301Proofs.SerialOrder

namespace Lax833301Proofs.SerialCuts

open Lax833301.Schedules Lax833301.Expansion Lax833301.SerialOrder
open Lax833301Proofs.SerialOrder

variable (T : Template) (time : T.Event → ℕ)

private def host (d : ℕ) : Event T (d+1) → T.Event
  | .inl u => .inl u
  | .inr (p,_) => .inr p

private theorem host_port (d : ℕ) (u : T.Event) (b : Bool) :
    host T d (port T d u b) = u := by cases u <;> rfl

private theorem block (d a : ℕ) (u : Event T (d+1)) :
    let b := a + time (host T d u) * length T time d
    b ≤ run T time (d+1) a u ∧ run T time (d+1) a u < b + length T time d := by
  cases u with
  | inl v => exact ⟨le_rfl,Nat.lt_add_of_pos_right (len_pos T time d)⟩
  | inr p => exact in_block T time d _ _

private theorem digit (d a : ℕ) (u : Event T (d+1)) :
    (run T time (d+1) a u - a) / length T time d = time (host T d u) := by
  obtain ⟨lo,hi⟩ := block T time d a u
  apply Nat.le_antisymm
  · apply Nat.le_of_lt_succ
    apply (Nat.div_lt_iff_lt_mul (len_pos T time d)).mpr
    rw [Nat.succ_mul]; omega
  · apply (Nat.le_div_iff_mul_le (len_pos T time d)).mpr
    omega

theorem injective (inj : Function.Injective time) (d a : ℕ) :
    Function.Injective (run T time d a) := by
  induction d generalizing a with
  | zero => intro x y h; cases x <;> cases y <;> simp_all [run] <;> rfl
  | succ d ih =>
    intro x y h
    have e := inj ((digit T time d a x).symm.trans
      ((congrArg (fun n => (n-a)/length T time d) h).trans (digit T time d a y)))
    cases x with
    | inl u => cases y with
               | inl v => exact congrArg Sum.inl (Sum.inl.inj e)
               | inr v => cases e
    | inr x =>
      obtain ⟨p,x⟩ := x
      cases y with
      | inl v => cases e
      | inr y =>
        obtain ⟨q,y⟩ := y
        obtain rfl : p=q := Sum.inr.inj e
        exact congrArg (fun v => Sum.inr (p,v)) (ih _ h)

/-- A cut in the serial event order has a bounded vertex cover in the directed
bipartite graph from past to future. Collectors go on the future side. -/
theorem cover (B : ℕ) (inj : Function.Injective time)
    (front : ∀ z, T.frontier time z ≤ B) (d a z : ℕ) :
    ∃ L R : Finset (Event T d), L.card ≤ 2+d*B ∧ R.card ≤ 2*d ∧
      ∀ u v, run T time d a u ≤ z → z < run T time d a v → arc T d u v →
        u ∈ L ∨ v ∈ R := by
  classical
  induction d generalizing a z with
  | zero =>
    refine ⟨Finset.univ,∅,?_,by simp,fun u _ _ _ _ => .inl (Finset.mem_univ u)⟩
    change (Finset.univ : Finset Bool).card ≤ _; simp
  | succ d ih =>
    by_cases az : a ≤ z
    · let len := length T time d
      let k := (z-a)/len
      let start (p : T.Probe) := a+time (.inr p)*len
      let F := Finset.univ.filter fun u => time u ≤ k ∧
        ∃ v, k < time v ∧ v ≠ Sum.inl T.collector ∧ T.arc u v
      let E := Finset.univ.filter fun u => time u = k
      have ecard : E.card ≤ 1 := Finset.card_le_one.mpr fun u hu v hv =>
        inj ((Finset.mem_filter.mp hu).2.trans (Finset.mem_filter.mp hv).2.symm)
      have fcard : F.card ≤ B := front k
      have past (u : Event T (d+1)) (h : run T time (d+1) a u ≤ z) : time (host T d u) ≤ k :=
        (digit T time d a u).symm.le.trans (Nat.div_le_div_right (Nat.sub_le_sub_right h a))
      have future (u : Event T (d+1)) (h : z < run T time (d+1) a u) : k ≤ time (host T d u) :=
        (Nat.div_le_div_right (Nat.sub_le_sub_right h.le a)).trans (digit T time d a u).le
      let rootL := F.image (fun u => port T d u true)
      let rootR := insert (port T d (.inl T.collector) false) (E.image (fun u => port T d u false))
      have lsize : rootL.card ≤ B := Finset.card_image_le.trans fcard
      have rsize : rootR.card ≤ 2 := (Finset.card_insert_le _ _).trans
        (by have h := (Finset.card_image_le (s := E) (f := fun u => port T d u false)).trans ecard; omega)
      have external {u v : T.Event} (h : T.arc u v)
          (lo : run T time (d+1) a (port T d u true) ≤ z)
          (hi : z < run T time (d+1) a (port T d v false)) :
          port T d u true ∈ rootL ∨ port T d v false ∈ rootR := by
        have hu := past _ lo; have hv := future _ hi
        rw [host_port] at hu hv
        by_cases c : v = .inl T.collector
        · subst v; exact .inr (Finset.mem_insert_self _ _)
        rcases hv.eq_or_lt with e|e
        · exact .inr (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,e.symm⟩)))
        · exact .inl (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hu,v,e,c,h⟩))
      have current {p : T.Probe} {x y : Event T d}
          (lo : run T time (d+1) a (.inr (p,x)) ≤ z)
          (hi : z < run T time (d+1) a (.inr (p,y))) : time (.inr p) = k :=
        Nat.le_antisymm (past _ lo) (future _ hi)
      by_cases present : ∃ p : T.Probe, time (.inr p) = k
      · obtain ⟨p,hp⟩ := present
        obtain ⟨L,R,ls,rs,covered⟩ := ih (start p) z
        let emb (v : Event T d) : Event T (d+1) := .inr (p,v)
        refine ⟨rootL ∪ L.image emb,rootR ∪ R.image emb,?_,?_,?_⟩
        · have := Finset.card_union_le rootL (L.image emb)
          have := Finset.card_image_le (s := L) (f := emb)
          rw [Nat.succ_mul]; omega
        · have := Finset.card_union_le rootR (R.image emb)
          have := Finset.card_image_le (s := R) (f := emb)
          omega
        · rintro _ _ lo hi (⟨u,v,h,rfl,rfl⟩|⟨q,x,y,h,rfl,rfl⟩)
          · exact (external h lo hi).imp (Finset.mem_union_left _) (Finset.mem_union_left _)
          · obtain rfl : q=p := Sum.inr.inj (inj ((current lo hi).trans hp.symm))
            exact (covered x y lo hi h).imp (fun hx => Finset.mem_union_right _ (Finset.mem_image_of_mem emb hx))
              (fun hy => Finset.mem_union_right _ (Finset.mem_image_of_mem emb hy))
      · refine ⟨rootL,rootR,?_,by omega,?_⟩
        · rw [Nat.succ_mul]; omega
        · rintro _ _ lo hi (⟨u,v,h,rfl,rfl⟩|⟨q,x,y,h,rfl,rfl⟩)
          · exact external h lo hi
          · exact False.elim (present ⟨q,current lo hi⟩)
    · exact ⟨∅,∅,by simp,by simp,fun u _ h _ _ => False.elim (az ((in_block T time (d+1) a u).1.trans h))⟩

end Lax833301Proofs.SerialCuts
