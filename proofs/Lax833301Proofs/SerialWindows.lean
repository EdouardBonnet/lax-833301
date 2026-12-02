import Lax833301Proofs.Compression
import Lax833301Proofs.GraphOutput
import Lax833301Proofs.SerialCuts

namespace Lax833301Proofs.SerialWindows

open Lax833301.Schedules Lax833301.Expansion Lax833301.SerialOrder Lax833301.Realization
open Lax833301.ThreePartition

structure OrderData (T : Template) (d : ℕ) where
  time : Clock T d
  injective : Function.Injective time
  distinct : Function.Injective (fun p : Interval T d × Bool => endpoint T d p.1 p.2)
  respects : ∀ u v, arc T d u v → time u < time v
  duration : ∀ i, time (endpoint T d i false) < time (endpoint T d i true)

variable {T : Template} {d t : ℕ}

theorem legal_arcs (T : Template) (d : ℕ) (f : Clock T d) (legal : Legal T d f) :
    ∀ u v, arc T d u v → f u < f v := by
  induction d with
  | zero => rintro _ _ ⟨rfl,rfl⟩; exact legal
  | succ d ih =>
    rintro _ _ (⟨u,v,h,rfl,rfl⟩|⟨p,x,y,h,rfl,rfl⟩)
    · exact legal.2.1 _ _ h
    · exact ih (child f p) (legal.1 p) x y h

private theorem interval_arc (I : Instance) (d : ℕ) (i : Interval (Lax833301.Tracks.template I) d) :
    let T := Lax833301.Tracks.template I
    arc T d (endpoint T d i false) (endpoint T d i true) := by
  let R := Lax833301.Tracks.template I
  induction d with
  | zero => exact ⟨rfl,rfl⟩
  | succ d ih =>
    rcases i with i|⟨p,i⟩
    · refine .inl ⟨.inl (R.opening i),.inl (R.closing i),?_,rfl,rfl⟩
      rcases i with i|⟨u,r⟩|v
      · exact rfl
      · exact .inl ⟨rfl,rfl⟩
      · exact .inl rfl
    · exact .inr ⟨p,_,_,ih i,rfl,rfl⟩

def ofTemplate (I : Instance) (d : ℕ) (f : Clock (Lax833301.Tracks.template I) d)
    (inj : Function.Injective f) (legal : Legal _ d f) : OrderData (Lax833301.Tracks.template I) d where
  time := f
  injective := inj
  distinct := GraphOutput.distinct_endpoints I d
  respects := legal_arcs _ d f legal
  duration i := legal_arcs _ d f legal _ _ (interval_arc I d i)

variable (O : OrderData T d)

abbrev OrderData.onset (i : Interval T d) := O.time (endpoint T d i false)
abbrev OrderData.finish (i : Interval T d) := O.time (endpoint T d i true)

theorem endpoint_time : Function.Injective (fun p : Interval T d × Bool => O.time (endpoint T d p.1 p.2)) :=
  O.injective.comp O.distinct

theorem start_inj : Function.Injective O.onset :=
  fun _ _ h => congrArg Prod.fst (endpoint_time O (a₁ := (_,false)) (a₂ := (_,false)) h)

theorem finish_inj : Function.Injective O.finish :=
  fun _ _ h => congrArg Prod.fst (endpoint_time O (a₁ := (_,true)) (a₂ := (_,true)) h)

noncomputable def living (z : ℕ) : Finset (Interval T d) := by
  classical exact Finset.univ.filter fun i => O.onset i ≤ z ∧ z ≤ O.finish i

theorem mem_living {i : Interval T d} {z : ℕ} : i ∈ living O z ↔ O.onset i ≤ z ∧ z ≤ O.finish i := by
  classical simp [living]

private theorem before_after (z : ℕ) : ∃ k, ∀ i ∈ living O z, O.onset i ≤ k ∧ k < O.finish i := by
  by_cases h : ∃ i, O.finish i = z
  · obtain ⟨j,rfl⟩ := h
    refine ⟨O.finish j - 1,fun i hi => ?_⟩
    obtain ⟨lo,hi⟩ := (mem_living O).mp hi
    have ne : O.onset i ≠ O.finish j := fun eq => Bool.noConfusion
      (congrArg Prod.snd (endpoint_time O (a₁ := (i,false)) (a₂ := (j,true)) eq))
    have hh := O.duration j
    change O.onset j < O.finish j at hh
    omega
  · refine ⟨z,fun i hi => ?_⟩
    obtain ⟨lo,hi⟩ := (mem_living O).mp hi
    exact ⟨lo,lt_of_le_of_ne hi (fun e => h ⟨i,e.symm⟩)⟩

private theorem total_sum (T : Template) (d : ℕ) (f : Clock T d) (z : ℕ) :
    total T d f z = ∑ i : Interval T d, if f (endpoint T d i false) ≤ z ∧ z < f (endpoint T d i true) then 1 else 0 := by
  induction d with
  | zero => simp [total,endpoint]; rfl
  | succ d ih =>
    change _ = ∑ i : T.Blocker ⊕ (T.Probe × Interval T d), _
    rw [Fintype.sum_sum_type,Fintype.sum_prod_type]
    change T.count _ _ _ + _ = _
    congr 1
    · simp [Template.count,Template.Active,endpoint] <;> exact (Finset.sum_boole _ _).symm
    · apply Finset.sum_congr rfl
      intro p _; exact ih (child f p)

theorem living_bound (tot : ∀ z, total T d O.time z ≤ 11*d+1) (z : ℕ) :
    (living O z).card ≤ 11*d+1 := by
  classical
  obtain ⟨k,hk⟩ := before_after O z
  have h := tot k
  rw [total_sum,Finset.sum_boole] at h
  exact (Finset.card_le_card (fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _,hk i hi⟩)).trans h

noncomputable def support (z : ℕ) (q : Coord d) : Finset (Interval T d) := by
  classical exact (living O z).filter fun i => uses T d i q

theorem support_bound (loads : ∀ z q, load T d O.time z q ≤ 11) (z : ℕ) (q : Coord d) :
    (support O z q).card ≤ 11 := by
  classical
  obtain ⟨k,hk⟩ := before_after O z
  have h := loads k q
  rw [Compression.load_sum,Finset.sum_boole] at h
  apply le_trans _ h
  apply Finset.card_le_card
  intro i hi
  obtain ⟨hl,used⟩ := Finset.mem_filter.mp hi
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(hk i hl).1,(hk i hl).2,used⟩

end Lax833301Proofs.SerialWindows
