import Lax833301Proofs.SweepCounts
import Lax833301Proofs.SweepAdjacency

namespace Lax833301Proofs.SweepWidth

open Lax833301.Schedules Lax833301.Expansion Lax833301.Realization Lax833301.SerialOrder
open Lax228581.TwinWidth SerialWindows SweepOrder SweepCounts SweepAdjacency CutSequence
open Compression (fiber mark anchor)

variable {T : Template} {d t : ℕ} (O : OrderData T d)

private lemma option_bound {α : Type} (o : Option α) : o.toFinset.card ≤ 1 := by
  cases o <;> simp [Option.toFinset]

private lemma retiring (c : ℕ) :
    ∃ R : Finset (Interval T d), R.card ≤ 1 ∧ ∀ i ∈ living O (hour T d t c),
      O.finish i < hour T d t (c+1) → i ∈ R := by
  classical
  let R := Finset.univ.filter fun i => O.finish i = hour T d t c
  refine ⟨R,Finset.card_le_one.mpr (fun _ a _ b => finish_inj O
    ((Finset.mem_filter.mp a).2.trans (Finset.mem_filter.mp b).2.symm)),?_⟩
  intro i hi late
  have lo := ((mem_living O).mp hi).2; have jump := hour_step (T := T) (d := d) (t := t) c
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega⟩

private theorem touches (loads : ∀ z q, load T d O.time z q ≤ 11)
    (c : ℕ) (label : Label T d t) : ∃ S : Finset (Interval T d), S.card ≤ 11 ∧
      ∀ v, key O (c+1) v = label → ∀ i ∈ living O (hour T d t c), ∀ k x,
        (graph T d t).Adj v (mark i k x) → i ∈ S := by
  classical
  let z := hour T d t c
  have fixed (q : Coord d) (j : Fin t) :
      ∀ i ∈ living O z, ∀ (k : Group t) x, (graph T d t).Adj (anchor q j) (mark i k x) → i ∈ support O z q :=
    fun _ hi _ _ e => Finset.mem_filter.mpr ⟨hi,anchor_uses e⟩
  cases label with
  | fixed q =>
    refine ⟨support O z q.1,support_bound O loads z q.1,?_⟩
    intro v eq; have h := describes O (c+1) v; rw [eq] at h
    rw [show v = anchor q.1 q.2 from h]; exact fixed _ _
  | fresh w =>
    have same {v : Vertex T d t} (eq : key O (c+1) v = .fresh w) : v = w := by
      have h := describes O (c+1) v; rw [eq] at h; exact h.1
    rcases w with ⟨u,j,b⟩|q|⟨a,m,b⟩
    · refine ⟨(owner u).toFinset,(option_bound _).trans (by decide),?_⟩
      intro v eq i _ k x adj
      rw [same eq] at adj
      exact Option.mem_toFinset.mpr ((owner_some O).mpr (adj_attached adj))
    · exact ⟨support O z q.1,support_bound O loads z q.1,fun v eq => same eq ▸ fixed _ _⟩
    · refine ⟨∅,by simp,?_⟩
      intro v eq i _ k x adj; rw [same eq] at adj; exact False.elim (marker_free _ _ _ _ _ _ adj)
  | group g =>
    refine ⟨∅,by simp,?_⟩
    intro v eq i _ k x adj
    have h := describes O (c+1) v; rw [eq] at h
    obtain ⟨_,_,_,rfl,_⟩ := h; exact False.elim (marker_free _ _ _ _ _ _ adj)
  | ordinary j out tag =>
    obtain ⟨R,size,retire⟩ := retiring O (t := t) c
    refine ⟨tag.toFinset ∪ R,(Finset.card_union_le _ _).trans (by have := option_bound tag; omega),?_⟩
    intro v eq i live k x adj
    have h := describes O (c+1) v; rw [eq] at h
    obtain ⟨u,b,rfl,_,_,pinEq⟩ := h
    by_cases remains : hour T d t (c+1) ≤ O.finish i
    · have h : tag = some i := pinEq.symm.trans ((pin_some O).mpr ⟨adj_attached adj,remains⟩)
      exact Finset.mem_union_left _ (Option.mem_toFinset.mpr h)
    · exact Finset.mem_union_right _ (retire i live (by omega))

private theorem live_group {c : ℕ} {v : Vertex T d t} {p : Interval T d × Group t}
    (eq : key O c v = .group (some p)) : p.1 ∈ living O (hour T d t c) ∧ ∃ x, v = mark p.1 p.2 x := by
  have h := describes O c v; rw [eq] at h
  obtain ⟨i,k,x,rfl,past,tag⟩ := h
  unfold groupTag at tag
  split at tag
  · rename_i finish
    obtain rfl := Option.some.inj tag
    exact ⟨(mem_living O).mpr ⟨ready O past,finish⟩,x,rfl⟩
  · contradiction

theorem intermediate [DecidableEq (Vertex T d t)] {B : ℕ} (cov : CutCover O B)
    (loads : ∀ z q, load T d O.time z q ≤ 11) (tot : ∀ z, total T d O.time z ≤ 11*d+1)
    (ht : 0<t) (c : ℕ) (r : Vertex T d t → Label T d t)
    (fr : Refines (key O c) r) (rg : Refines r (key O (c+1))) :
    Safe (graph T d t) (11*t^2 + allowance d B*t) (bags r) := by
  classical
  obtain ⟨D,dcap,primary⟩ := basic_bound O cov tot ht c
  intro A hA; obtain ⟨x,rfl⟩ := mem_bags.mp hA
  obtain ⟨S,scap,neighbors⟩ := touches O loads c (key O (c+1) x)
  let Gs := (S ×ˢ (Finset.univ : Finset (Group t))).image (fun p => (Label.group (some p) : Label T d t))
  have gs : Gs.card ≤ 11*t^2 := by
    apply Finset.card_image_le.trans
    simpa only [Finset.card_product,Finset.card_univ,Lax833301.Realization.Group,Fintype.card_prod,Fintype.card_fin,pow_two]
      using Nat.mul_le_mul_right (t*t) scap
  apply le_trans (charge fr x (D ∪ Gs) ?_) ((Finset.card_union_le _ _).trans (by omega))
  intro y _ mixed
  have someEdge : ∃ a ∈ block r (r x), ∃ b ∈ block r (r y), (graph T d t).Adj a b := by
    by_contra! absent; exact mixed (.inr absent)
  obtain ⟨a,ha,b,hb,adj⟩ := someEdge
  have rb := mem_block.mp hb
  by_cases main : Basic O c (key O c b)
  · exact ⟨b,rb,Finset.mem_union_left _ (primary b main)⟩
  cases eq : key O c b with
  | fixed q => rw [eq] at main; exact False.elim (main trivial)
  | ordinary j row pin => rw [eq] at main; exact False.elim (main trivial)
  | fresh v =>
    have h := describes O c b; rw [eq] at h
    obtain ⟨rfl,pending⟩ := h
    rw [eq] at main
    change stamp O b ≠ c+1 at main
    have next : Pending O (c+1) b := by
      cases pending with
      | ordinary _ _ _ h => exact .ordinary _ _ _ (by omega)
      | marker _ _ _ h => exact .marker _ _ _ (by omega)
    have hom := pending_homogeneous O rg x b next
    rw [rb] at hom; exact False.elim (mixed hom)
  | group p =>
    cases p with
    | none => rw [eq] at main; exact False.elim (main trivial)
    | some p =>
      obtain ⟨live,z,hz⟩ := live_group O eq
      have member := neighbors a (rg (mem_block.mp ha)) p.1 live p.2 z (hz ▸ adj)
      refine ⟨b,rb,Finset.mem_union_right _ ?_⟩
      rw [eq]
      exact Finset.mem_image_of_mem _ (Finset.mem_product.mpr ⟨member,Finset.mem_univ _⟩)

end Lax833301Proofs.SweepWidth
