import Lax833301Proofs.Partitions
import Lax833301.FiberObservation

namespace Lax833301Proofs.Compression

open Lax833301 Lax833301.Schedules Lax833301.Expansion Lax833301.Realization
open Lax833301.RedCounting Lax228581.TwinWidth Lax833301Proofs.Partitions

noncomputable section
open scoped Classical

variable {T : Template} {d t w : ℕ}

abbrev fiber (v : Node T d) (i : Fin t) (x : Bits t) : Vertex T d t := .inl (v,i,x)
abbrev mark (i : Interval T d) (k : Group t) (x : Bits t) : Vertex T d t := .inr (.inr (i,k,x))
abbrev anchor (q : Coord d) (j : Fin t) : Vertex T d t := .inr (.inl (q,j))

private lemma code_rank_lt (k : Group t) (h : t^2 < 2^t) : k.1.val*t+k.2.val+1 < 2^t := by
  have h' := Nat.mul_le_mul_right t (show k.1.val+1 ≤ t from k.1.isLt)
  have := k.2.isLt
  rw [Nat.add_mul] at h'; nlinarith [sq t]

private lemma bits_determine {a b : ℕ} (ha : a < 2^t) (hb : b < 2^t)
    (h : ∀ j : Fin t, a.testBit j = b.testBit j) : a = b := by
  apply Nat.eq_of_testBit_eq
  intro j; by_cases hj : j < t
  · exact h ⟨j,hj⟩
  · have e := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_of_not_gt hj)
    rw [Nat.testBit_lt_two_pow (ha.trans_le e), Nat.testBit_lt_two_pow (hb.trans_le e)]

private lemma code_ne_zero (h : t^2 < 2^t) (k : Group t) : ∃ j, code k j = true := by
  by_contra! hn
  have e := bits_determine (code_rank_lt k h) (show 0 < 2^t by positivity)
    (fun j => by simpa [code] using hn j)
  omega

private lemma code_injective (h : t^2 < 2^t) : Function.Injective (@code t) := by
  intro k l e
  have eqn := bits_determine (code_rank_lt k h) (code_rank_lt l h) (congrFun e)
  have eqn' : t*k.1.val+k.2.val = t*l.1.val+l.2.val := by simpa only [Nat.mul_comm t, Nat.add_right_cancel_iff] using eqn
  have second := congrArg (· % t) eqn'
  simp only [Nat.mul_add_mod, Nat.mod_eq_of_lt k.2.isLt, Nat.mod_eq_of_lt l.2.isLt] at second
  rw [second, Nat.add_right_cancel_iff] at eqn'
  exact Prod.ext (Fin.ext (Nat.eq_of_mul_eq_mul_left (by omega : 0 < t) eqn')) (Fin.ext second)

variable (S : PartitionSequence (graph T d t) w)

private def compressed (v : Node T d) (z : ℕ) := ∃ i : Fin t, (hits S z (fiber v i)).card ≤ w+2

private lemma eventually_compressed (ht : 0 < t) (v : Node T d) : ∃ z, compressed S v z :=
  ⟨S.stepCount,⟨0,ht⟩, (hits_last S _).trans (by omega)⟩

noncomputable def time (ht : 0 < t) (v : Node T d) : ℕ := Nat.find (eventually_compressed S ht v)

lemma at_time (ht : 0 < t) (v : Node T d) : compressed S v (time S ht v) :=
  Nat.find_spec (eventually_compressed S ht v)

lemma before_time (ht : 0 < t) {v : Node T d} {z : ℕ} (hz : z < time S ht v) (i : Fin t) :
    w+2 < (hits S z (fiber v i)).card := by
  by_contra! h
  exact Nat.find_min (eventually_compressed S ht v) hz ⟨i,h⟩

private lemma time_positive (ht : 0 < t) (start : w+3 < 2^t) (v : Node T d) : 0 < time S ht v := by
  by_contra! h
  obtain ⟨i,hi⟩ := at_time S ht v
  rw [Nat.le_zero.mp h, hits_zero S _ (fun _ _ e => by simpa using e)] at hi
  simpa [Bits,Fintype.card_fun] using (show Fintype.card (Bits t) < 2^t by omega)

private lemma adj_fiber {u v : Node T d} (uv : nodeArc u v) (vu : ¬ nodeArc v u)
    (j i : Fin t) (y x : Bits t) : (graph T d t).Adj (fiber v i x) (fiber u j y) ↔ x j = true := by
  have hne : u ≠ v := fun h => vu (h ▸ uv)
  simp [graph, SimpleGraph.fromRel_adj,edge,uv,vu,Ne.symm hne]

lemma arc_time (ht : 0 < t) (start : w+3 < 2^t) {u v : Node T d} (uv : nodeArc u v)
    (vu : ¬ nodeArc v u) : time S ht u < time S ht v := by
  have pos := time_positive S ht start u
  let z := time S ht u - 1
  have hz : z < time S ht u := by dsimp [z]; omega
  have next : z+1 = time S ht u := by dsimp [z]; omega
  by_contra! h
  obtain ⟨i,hi⟩ := at_time S ht v
  have inj : Function.Injective (part S z ∘ fiber v i) := by
    intro x y same
    funext j; by_contra diff
    have small := separated S same (fiber u j) (fun a => by
      rw [adj_fiber uv vu, adj_fiber uv vu]; cases hx : x j <;> cases hy : y j <;> simp_all)
    exact (Nat.not_le_of_gt (before_time S ht hz j)) (small.trans (by omega))
  have full : (hits S z (fiber v i)).card = 2^t := by
    rw [hits,Finset.card_image_of_injective _ inj]; simp [Bits, Fintype.card_fun]
  have a := hits_step S z (fiber v i); rw [next,full] at a
  have b := (hits_anti S h (fiber v i)).trans hi
  omega

private lemma adj_open (i : Interval T d) (k : Group t) (j : Fin t) (x a : Bits t) :
    (graph T d t).Adj (fiber (.inl (endpoint T d i false)) j x) (mark i k a) ↔ x k.1 = true := by
  simp [graph,SimpleGraph.fromRel_adj,edge]

private lemma adj_aux (i l : Interval T d) (k : Group t) (j : Fin t) (x a : Bits t) :
    (graph T d t).Adj (mark i k x) (fiber (.inr l) j a) ↔ i = l ∧ code k j = true := by
  simp [graph,SimpleGraph.fromRel_adj,edge]

private lemma adj_anchor (i : Interval T d) (k : Group t) (q : Coord d) (j : Fin t) (x : Bits t) :
    (graph T d t).Adj (anchor q j) (mark i k x) ↔ uses T d i q ∧ x j = true := by
  simp [graph,SimpleGraph.fromRel_adj,edge]

private lemma anchor_aux (q : Coord d) (j l : Fin t) (i : Interval T d) (y : Bits t) :
    ¬ (graph T d t).Adj (anchor q j) (fiber (.inr i) l y) := by
  simp [graph,SimpleGraph.fromRel_adj,edge]

private lemma distinct_intervals (ht : 0 < t) (codes : t^2 < 2^t) {i l : Interval T d} (hil : i ≠ l)
    (k k' : Group t) (x y : Bits t) {z : ℕ} (hz : z < time S ht (.inr i)) :
    part S z (mark i k x) ≠ part S z (mark l k' y) := by
  intro same; obtain ⟨j,hj⟩ := code_ne_zero codes k
  have h := separated S same (fiber (.inr i) j) (fun a => by simp [adj_aux,hj,Ne.symm hil])
  have := before_time S ht hz j; omega

private lemma distinct_groups (ht : 0 < t) (codes : t^2 < 2^t) (i : Interval T d)
    {k k' : Group t} (hkk : k ≠ k') (x y : Bits t) {z : ℕ} (hz : z < time S ht (.inr i)) :
    part S z (mark i k x) ≠ part S z (mark i k' y) := by
  intro same
  have hn : ¬ ∀ j, code k j = code k' j := fun h => hkk (code_injective codes (funext h))
  push_neg at hn; obtain ⟨j,hj⟩ := hn
  have h := separated S same (fiber (.inr i) j) (fun a => by
    simp only [adj_aux, true_and]; cases ha : code k j <;> cases hb : code k' j <;> simp_all)
  have := before_time S ht hz j; omega

private lemma distinct_anchor (ht : 0 < t) (codes : t^2 < 2^t) (i : Interval T d)
    (k : Group t) (x : Bits t) (q : Coord d) (j : Fin t) {z : ℕ} (hz : z < time S ht (.inr i)) :
    part S z (mark i k x) ≠ part S z (anchor q j) := by
  intro same; obtain ⟨l,hl⟩ := code_ne_zero codes k
  have h := separated S same (fiber (.inr i) l) (fun a => by simp [adj_aux,hl,anchor_aux])
  have := before_time S ht hz l; omega

private def active (T : Template) (d : ℕ) (f : Clock T d) (z : ℕ) (q : Coord d) (i : Interval T d) :=
  f (endpoint T d i false) ≤ z ∧ z < f (endpoint T d i true) ∧ uses T d i q

private theorem load_sum (T : Template) (d : ℕ) (f : Clock T d) (z : ℕ) (q : Coord d) :
    load T d f z q = ∑ i, if active T d f z q i then 1 else 0 := by
  induction d with
  | zero => simp [load, active, endpoint, uses]; rfl
  | succ d ih =>
    obtain ⟨r,q⟩ := q
    change _ = ∑ i : T.Blocker ⊕ (T.Probe × Interval T d), _
    rw [Fintype.sum_sum_type,Fintype.sum_prod_type]
    change T.count _ _ _ + _ = _
    congr 1
    · simp [Template.count,Template.Active,active,endpoint,uses, and_assoc] <;> exact (Finset.sum_boole _ _).symm
    · apply Finset.sum_congr rfl
      intro p _
      by_cases hp : T.test p = r
      · simp [hp,ih,active,endpoint,uses,child, -Finset.sum_boole]
        apply Finset.sum_congr (by ext; simp)
        intro i _; split <;> rename_i h <;> simp [h]
      · simp [hp,active,uses]

private lemma classes_hits (z : ℕ) (f : Bits t → Vertex T d t) :
    classes (part S z ∘ f) = hits S z f := by
  ext; simp [classes,hits]

/-- At each cut the live intervals using the given coordinate supply all the
opening fibers, marker parts and red neighborhoods needed for the count. -/
theorem observation (ht : 0 < t) (codes : t^2 < 2^t) (start : w+3 < 2^t)
    (z : ℕ) (q : Coord d) : Nonempty (Observation
      (load T d (fun e => time S ht (.inl e)) z q) t w) := by
  let f : Clock T d := fun e => time S ht (.inl e)
  let Live := {i : Interval T d // active T d f z q i}
  have size : Fintype.card Live = load T d f z q := by
    rw [load_sum,Finset.sum_boole]; exact Fintype.card_subtype _
  let live := (Fintype.equivFinOfCardEq size).symm
  let I (a : Fin (load T d f z q)) : Interval T d := (live a).val
  have facts (a) : active T d f z q (I a) := (live a).property
  let op (a) : Node T d := .inl (endpoint T d (I a) false)
  let j₀ (a) : Fin t := (at_time S ht (op a)).choose
  have small (a) := (at_time S ht (op a)).choose_spec
  have early (a) : z < time S ht (.inr (I a)) :=
    (facts a).2.1.trans (arc_time S ht start (u := .inl (endpoint T d (I a) true))
      (v := .inr (I a)) rfl id)
  let opening a := part S (time S ht (op a)) ∘ fiber (op a) (j₀ a)
  let marker (k : Marker (load T d f z q) t) := part S z ∘ mark (I k.1) k.2
  refine ⟨⟨Finset (Vertex T d t),opening,marker,fun j => red S z (anchor q j),(fun a => by simpa only [opening,classes_hits] using small a),?_,?_,?_,
    fun j => red_bound S z (anchor q j)⟩⟩
  · intro a j k hmix
    obtain ⟨x,y,hxy,hbit⟩ := hmix
    have h := separated S hxy (mark (I a) (j,k)) (fun v => by
      rw [adj_open,adj_open]; cases hx : x j <;> cases hy : y j <;> simp_all)
    have later := hits_anti S (facts a).1 (mark (I a) (j,k))
    change (classes (part S z ∘ mark (I a) (j,k))).card ≤ w+2
    rw [classes_hits]; exact later.trans (h.trans (Nat.le_succ _))
  · rintro ⟨a,k⟩ ⟨b,l⟩ x y hxy
    have hab : I a = I b := by
      by_contra h; exact distinct_intervals S ht codes h k l x y (early a) hxy
    have E : a = b := live.injective (Subtype.ext hab); subst b
    have hkl : k = l := by
      by_contra h; exact distinct_groups S ht codes (I a) h x y (early a) hxy
    rw [hkl]
  · rintro ⟨a,k⟩ j x y hxy hbit
    apply red_of_mixed S rfl hxy.symm (distinct_anchor S ht codes (I a) k x q j (early a))
    rw [adj_anchor,adj_anchor]; have used := (facts a).2.2
    cases hx : x j <;> cases hy : y j <;> simp_all

end
end Lax833301Proofs.Compression
