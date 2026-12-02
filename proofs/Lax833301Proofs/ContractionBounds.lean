import Lax833301.ContractionBounds
import Lax833301Proofs.SweepWidth

namespace Lax833301Proofs.ContractionBounds

open Lax833301.Schedules Lax833301.Expansion Lax833301.Realization Lax833301.SerialOrder
open Lax833301.ThreePartition Lax833301.Tracks Lax833301.Instances Lax833301.GraphOutput
open Lax228581.TwinWidth SerialWindows SweepOrder SweepCounts SweepAdjacency CutSequence

private theorem first_bags {V K : Type} [Fintype V] [DecidableEq V] {f : V → K} (inj : Function.Injective f) :
    bags f = singletonPartition V := by
  classical
  have one (v : V) : block f (f v) = {v} := by ext x; simp [inj.eq_iff]
  ext A; simp [mem_bags,singletonPartition,one]

private theorem last_cut {T : Template} {d t : ℕ} (O : OrderData T d) :
    ∃ c, (∀ v : Vertex T d t, stamp O v ≤ c) ∧ ∀ i, O.finish i < hour T d t c := by
  classical
  let m := (∑ i, O.finish i)+1
  let s := 3*stride T d t
  let c := m*s + ∑ v : Vertex T d t, stamp O v
  have pos : 0<s := by dsimp [s,stride]; omega
  have cut : m ≤ hour T d t c := (Nat.le_div_iff_mul_le pos).mpr (Nat.le_add_right _ _)
  refine ⟨c,fun v => ?_,fun i => ?_⟩
  · exact (Finset.single_le_sum (f := stamp O) (fun _ _ => Nat.zero_le _) (Finset.mem_univ v)).trans (Nat.le_add_left _ _)
  · exact lt_of_lt_of_le (Nat.lt_succ_of_le (Finset.single_le_sum (f := O.finish)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))) cut

private theorem sequence {T : Template} {d t B : ℕ} (O : OrderData T d) [DecidableEq (Vertex T d t)]
    (cov : CutCover O B) (loads : ∀ z q, load T d O.time z q ≤ 11)
    (tot : ∀ z, total T d O.time z ≤ 11*d+1) (ht : 0<t) :
    HasTwinWidthAtMost (graph T d t) (11*t^2+allowance d B*t) := by
  classical
  let w := 11*t^2+allowance d B*t
  let G := graph T d t
  have chain (n : ℕ) : Path G w (bags (key O (t := t) 0)) (bags (key O n)) := by
    induction n with
    | zero => exact .nil (SweepWidth.intermediate O cov loads tot ht 0 _ (fun {_ _} e => e) (refines O (by omega)))
    | succ n path =>
      exact path.trans (smooth _ _ (refines O (by omega)) (SweepWidth.intermediate O cov loads tot ht n))
  obtain ⟨c,done,retired⟩ := last_cut (t := t) O
  obtain ⟨D,cap,primary⟩ := basic_bound O cov tot ht c
  have allKeys (v : Vertex T d t) : key O c v ∈ D := by
    apply primary
    rcases v with ⟨u,j,x⟩|q|⟨i,k,x⟩
    · simp [key,done,Basic]
    · trivial
    · simp [key,done,groupTag,Nat.not_le_of_gt (retired i),Basic]
  let last : Vertex T d t → Label T d t := fun _ => .group none
  have tail : Path G w (bags (key O c)) (bags last) := by
    apply smooth _ _ (fun {_ _} _ => rfl)
    intro r fr _ A hA
    obtain ⟨x,rfl⟩ := mem_bags.mp hA
    apply (charge fr x D (fun y _ _ => ⟨y,rfl,allKeys y⟩)).trans
    exact cap.trans (Nat.le_add_left _ _)
  have path := (chain c).trans tail
  rw [first_bags (initial O)] at path
  apply upper path
  apply Finset.card_le_one.mpr
  intro A ha B hb
  obtain ⟨x,rfl⟩ := mem_bags.mp ha; obtain ⟨y,rfl⟩ := mem_bags.mp hb
  rfl

/--
---
conclusion: Lax833301.ContractionBounds.contract
---
Process the marker groups before their opening and the auxiliary fibers
after their closing. Group completed ordinary vertices by fiber index, future
outneighbors, and the interval to which they remain attached. Across each
cut the possible outneighbor sets have bounded cardinality by the serial
cut cover. Untouched vertices are homogeneous on the current parts, and
each anchor sees live groups on at most 11 intervals. Refining each change
of partition into binary merges preserves these red-degree bounds.
-/
theorem contract (d B : ℕ) (_hd : 0 < d) : ∃ A : ℕ,
    ∀ (I : Instance) (time : (template I).Event → ℕ),
    Function.Injective time → (template I).Respects time →
    (∀ z, (template I).frontier time z ≤ B) →
    let order := run (template I) time d 0
    Legal (template I) d order → (∀ z q, load (template I) d order z q ≤ 11) →
    (∀ z, total (template I) d order z ≤ 11*d+1) →
    ∀ (t : ℕ) (J : Input), 0 < t → t^2 < 2^t → Represents I d t J →
      twinWidth J.graph ≤ 11*t^2 + A*t := by
  classical
  refine ⟨allowance d B,?_⟩
  intro I time inj _ front order legal loads tot t J ht _ rep
  let T := template I
  let f := run T time d 0
  let O := ofTemplate I d f (SerialCuts.injective T time inj d 0) legal
  have cov : CutCover O B := SerialCuts.cover T time B inj front d 0
  obtain ⟨s⟩ := sequence O cov loads tot ht
  obtain ⟨iso⟩ := rep
  exact Nat.sInf_le (show HasTwinWidthAtMost J.graph (11*t^2+allowance d B*t) from
    ⟨Lax228581Proofs.Main.mapIsoPartitionSequence iso.symm s⟩)

end Lax833301Proofs.ContractionBounds
