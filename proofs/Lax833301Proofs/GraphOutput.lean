import Lax833301.GraphOutput
import Lax833301.SkeletonOutput
import Mathlib.Tactic

namespace Lax833301Proofs.GraphOutput

open Lax833301 Lax833301.Schedules Lax833301.Expansion Lax833301.Realization
open Lax833301.ThreePartition Lax833301.Tracks Lax833301.Instances Lax833301.PathBags
open Lax833301.SkeletonOutput Lax833301.GraphOutput Lax434930.PolynomialTime Lax183560.PathDecomposition

private theorem distinct_endpoints (I : Instance) (d : ℕ) :
    Function.Injective (fun p : Interval (template I) d × Bool => endpoint (template I) d p.1 p.2) := by
  induction d with
  | zero =>
    rintro ⟨⟨⟩,u⟩ ⟨⟨⟩,v⟩ h
    change u = v at h
    cases h; rfl
  | succ d ih =>
    rintro ⟨(i|⟨p,i⟩),a⟩ ⟨(j|⟨q,j⟩),b⟩ eq
    · have pair : (i,a) = (j,b) := by
        cases a <;> cases b <;> exact Sum.inr.inj (Sum.inr.inj (Sum.inl.inj eq))
      cases pair; rfl
    · cases a <;> cases eq
    · cases b <;> cases eq
    · have step : (p,endpoint (template I) d i a) = (q,endpoint (template I) d j b) := Sum.inr.inj eq
      have pairs : (i,a) = (j,b) := ih (congrArg Prod.snd step)
      have pq : p=q := congrArg Prod.fst step
      cases pq; cases pairs; rfl

private theorem preimage_mem {V : Type} {n : ℕ} {v : Fin n} {S : Finset V} {e : Fin n ≃ V} :
    v ∈ preimageBag e S ↔ e v ∈ S := by classical simp [preimageBag]

/--
---
conclusion: Lax833301.GraphOutput.write
---
Lift the skeleton decomposition through the numbered graph. Its width
bound follows from the injectivity of the endpoints and the size of each
event fiber and marker group. The bag order is the one used by the writer.
-/
theorem write (d t : ℕ) (hd : 0 < d) (ht : 0 < t) :
    ∃ p : ℕ, ∃ F : Word → Word, Poly F ∧ ∀ I : Instance, ∃ J : Input,
      F I.bits = J.bits ∧ J.Bounded p ∧ Represents I d t J := by
  classical
  obtain ⟨h,F,poly,writer⟩ := encode_graph d t hd ht
  refine ⟨sizeBound d t h,F,poly,?_⟩
  intro I
  obtain ⟨D,small,n,e,output⟩ := writer I
  have together (i : Interval (template I) d) : ∃ j,
      endpoint (template I) d i false ∈ D.bag j ∧ endpoint (template I) d i true ∈ D.bag j := by
    by_cases same : endpoint (template I) d i false = endpoint (template I) d i true
    · obtain ⟨j,hj⟩ := D.vertex_mem_bag (endpoint (template I) d i false)
      exact ⟨j,hj,same ▸ hj⟩
    · exact D.edge_mem_bag ⟨same,Or.inl (Or.inr ⟨i,rfl,rfl⟩)⟩
  obtain ⟨P,ord,bags⟩ := PathBags.lift (t := t) D together
  let G := (graph (template I) d t).comap e
  let Q : PathDecomposition G := {
    length := D.length
    bag := fun j => preimageBag e (bag (D.bag j))
    vertex_mem_bag := by
      intro v
      obtain ⟨l,hv⟩ := P.vertex_mem_bag (e v)
      exact ⟨ord.symm l,preimage_mem.mpr (by rw [← bags, ord.apply_symm_apply]; exact hv)⟩
    edge_mem_bag := by
      intro u v adj
      obtain ⟨l,hu,hv⟩ := P.edge_mem_bag (u := e u) (v := e v) adj
      refine ⟨ord.symm l,preimage_mem.mpr ?_,preimage_mem.mpr ?_⟩ <;>
        rw [← bags,ord.apply_symm_apply] <;> assumption
    bag_indices_interval := by
      rintro v i j l ⟨ij,jl,hi,hl⟩
      rw [preimage_mem,← bags] at hi hl ⊢
      exact P.bag_indices_interval _ _ _ _ ⟨ord.monotone ij,ord.monotone jl,hi,hl⟩ }
  refine ⟨⟨n,G,Q⟩,output,?_,⟨SimpleGraph.Iso.comap e _⟩⟩
  intro j
  let S := bag (t := t) (D.bag j)
  let send (v : preimageBag e S) : S := ⟨e v,preimage_mem.mp v.property⟩
  have inj : Function.Injective send := fun u v eq => Subtype.ext (e.injective (congrArg Subtype.val eq))
  have first : (preimageBag e S).card ≤ S.card := by simpa using Fintype.card_le_of_injective send inj
  have geom := PathBags.size (t := t) (D.bag j) (distinct_endpoints I d)
  have mono : sizeBound d t (D.bag j).card ≤ sizeBound d t h := by
    unfold sizeBound
    gcongr
    exact small j
  exact first.trans (geom.trans (mono.trans (Nat.le_succ _)))

end Lax833301Proofs.GraphOutput
