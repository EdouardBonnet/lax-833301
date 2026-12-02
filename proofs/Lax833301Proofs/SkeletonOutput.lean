import Lax833301Proofs.MatrixEntries
import Lax833301.SkeletonOutput

namespace Lax833301Proofs.SkeletonOutput

open Lax434930.PolynomialTime Lax323828Proofs.PCPFoundation.Complexity Lax183560.PathDecomposition
open Lax833301 Lax833301.Tracks Lax833301.ThreePartition Lax833301.Instances Lax833301.PathBags
open Lax833301.Realization Lax833301.SkeletonOutput
open WordTables TableScan Enumeration GraphDomains MatrixQueries

private theorem order {A : Instance → Type} (D : Dom A) :
    Reads Instance.bits (fun I => (D.elems I).length) := by
  have h := D.emit id (fun _ _ => [true]) (Writes.input _) (Writes.const [true])
  apply num_congr h.length
  intro I
  have e (s : List (A I)) : (s.flatMap fun _ => [true]).length = s.length := by
    induction s with | nil => rfl | cons a rest ih => simp [ih]
  exact e _

private theorem reorder {A : Instance → Type} (D : Dom A) (I : Instance) {α : Type} (f : A I → α) :
    (D.elems I).map f = List.ofFn (fun i => f (numbering D I i)) :=
  (List.ofFn_getElem_eq_map (D.elems I) f).symm

private theorem row_bits {A : Instance → Type} (D : Dom A) (I : Instance) (f : A I → Bool) :
    (D.elems I).flatMap (fun a => [f a]) = List.ofFn (fun i => f (numbering D I i)) := by
  rw [←reorder]
  exact List.map_eq_flatMap.symm

private noncomputable def outputGraph (d t : ℕ) (I : Instance) :=
  (graph (template I) d t).comap (numbering (vertices d t) I)

private noncomputable def outputBags (d t : ℕ) (I : Instance) (j : Fin (ExpandedBags.length I d)) :=
  preimageBag (numbering (vertices d t) I) (bag (ExpandedBags.here I d j.val))

private noncomputable def adjMatrix (d t : ℕ) (I : Instance) : Word := by
  classical exact (List.ofFn fun a => List.ofFn fun b => decide ((outputGraph d t I).Adj a b)).flatten

private noncomputable def bagMatrix (d t : ℕ) (I : Instance) : Word := by
  classical exact (List.ofFn fun j => List.ofFn fun v => decide (v ∈ outputBags d t I j)).flatten

private theorem adjacency (d t : ℕ) : Writes Instance.bits (adjMatrix d t) := by
  classical
  let V := vertices d t
  let A := fun I a b => (graph (template I) d t).Adj a b
  apply word_congr (V.emit id (fun I a => (V.elems I).flatMap (fun b => [decide (A I a b)])) (Writes.input _) ?_)
  · intro I
    change (V.elems I).flatMap _ = _
    unfold adjMatrix
    apply congrArg List.flatten
    refine (reorder V I (fun a => (V.elems I).flatMap fun b => [decide (A I a b)])).trans ?_
    apply congrArg List.ofFn
    funext a
    exact row_bits V I (fun b => decide (A I (numbering V I a) b))
  let outer := fun z : Sigma (fun I => Vertex (template I) d t) => pair z.1.bits (V.code _ z.2)
  apply V.emit (key := outer) Sigma.fst (fun z b => [decide (A z.1 z.2 b)]) (fstW (Writes.input _))
  let key := fun z : (a : Sigma (fun I => Vertex (template I) d t)) × Vertex (template a.1) d t =>
    pair (outer z.1) (V.code _ z.2)
  have input := Writes.input key
  let S : Source key := ⟨fun z => z.1.1,fstW (fstW input)⟩
  let a : Text key := ⟨fun z => V.code _ z.1.2,sndW (fstW input)⟩
  let b : Text key := ⟨fun z => V.code _ z.2,sndW input⟩
  exact ((MatrixEntries.adjacent S d t a b).tests.congr
    (fun z => MatrixEntries.adjacent_at S z d t a b z.1.2 z.2 rfl rfl)).write

private theorem bagCount (d : ℕ) : Reads Instance.bits (fun I => ExpandedBags.length I d) :=
  num_congr (BagQueries.length (⟨id,Writes.input _⟩ : Source Instance.bits) d).reads
    (fun I => BagQueries.length_at _ I d)

private theorem bags (d t : ℕ) : Writes Instance.bits (bagMatrix d t) := by
  classical
  let V := vertices d t
  let m := fun I => ExpandedBags.length I d
  let H := fun (I : Instance) (j : Fin (m I)) (v : Vertex (template I) d t) =>
    v ∈ bag (ExpandedBags.here I d j.val)
  apply word_congr (rows (bagCount d) (a := fun z => (V.elems z.1).flatMap (fun v => [decide (H z.1 z.2 v)])) ?_)
  · intro I
    unfold bagMatrix
    apply congrArg List.flatten
    apply congrArg List.ofFn
    funext j
    refine (row_bits V I (fun v => decide (H I j v))).trans ?_
    apply congrArg List.ofFn
    funext v
    simp [outputBags,preimageBag,H,V]
  let outer := withIndex (n := m) Instance.bits
  apply V.emit (key := outer) Sigma.fst (fun z v => [decide (H z.1 z.2 v)]) (fstW (Writes.input _))
  let key := fun z : (v : Row m) × Vertex (template v.1) d t => pair (outer z.1) (V.code _ z.2)
  have input := Writes.input key
  let S : Source key := ⟨fun z => z.1.1,fstW (fstW input)⟩
  let a : Text key := ⟨fun z => V.code _ z.2,sndW input⟩
  let j : Number key := ⟨fun z => z.1.2.val,num_comp (u := Sigma.fst) (Reads.index m Instance.bits) (fstW input)⟩
  exact ((MatrixEntries.liftQuery S d a j).tests.congr (fun z => MatrixEntries.lift_at S z d t a j z.2 rfl)).write

/--
---
conclusion: Lax833301.SkeletonOutput.encode_graph
---
Enumerate the actual vertices in the same order in every row. A pair of
indices specifies an adjacency query, and a bag index and vertex specify a
bag query. Both queries recurse to fixed depth and use polynomial-time
arithmetic on the unary input. Concatenating the two matrices and their
dimension fields gives a single polynomial-time transducer.
-/
theorem encode_graph (d t : ℕ) (_hd : 0 < d) (_ht : 0 < t) :
    ∃ h : ℕ, ∃ F : Word → Word, Poly F ∧ ∀ I : Instance,
      ∃ D : PathDecomposition (skeleton (template I) d), (∀ j, (D.bag j).card ≤ h) ∧
      ∃ n : ℕ, ∃ e : Fin n ≃ Vertex (template I) d t,
        F I.bits = encode ((graph (template I) d t).comap e) D.length
          (fun j => preimageBag e (bag (D.bag j))) := by
  classical
  let V := vertices d t
  have machine := ((((order V).numeral.append (adjacency d t)).append (bagCount d).numeral).append (bags d t)).machine
  obtain ⟨F,poly,out⟩ := machine
  exact ⟨ExpandedBags.width d,F,poly,fun I => ⟨ExpandedBags.decomposition I d,
    fun j => ExpandedBags.width_bound I d j,_,numbering V I,out I⟩⟩

end Lax833301Proofs.SkeletonOutput
