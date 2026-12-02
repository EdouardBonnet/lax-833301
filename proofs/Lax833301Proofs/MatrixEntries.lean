import Lax833301Proofs.BagQueries

namespace Lax833301Proofs.MatrixEntries

open Lax434930.PolynomialTime Lax323828Proofs.PCPFoundation.Complexity
open Lax833301 Lax833301.Tracks Lax833301.ThreePartition Lax833301.Expansion Lax833301.Realization Lax833301.PathBags
open MatrixQueries LabelQueries ScheduleQueries BagQueries GraphDomains
open scoped LabelQueries

variable {X : Type} {k : X → Word}

noncomputable def nodeQuery (S : Source k) (d : ℕ) (a b : Text k) : Test k :=
  a.secondTag.neg ⋏ b.secondTag.select (a.right.same (endWord d b.right true)) (arcQuery S d a.right b.right)

lemma node_at (S : Source k) (x : X) (d : ℕ) (a b : Text k) (u v : Node (template (S.instanceAt x)) d)
    (ha : a.val x = (nodes d).code (S.instanceAt x) u) (hb : b.val x = (nodes d).code (S.instanceAt x) v) :
    (nodeQuery S d a b).val x ↔ nodeArc u v := by
  classical
  let I := S.instanceAt x
  rcases u with u | u <;> rcases v with v | v
  · have h := arc_at S x d a.right b.right u v (by simp [ha,nodes]) (by simp [hb,nodes])
    simp [nodeQuery,ha,hb,nodes,h,nodeArc]
  · have h := end_at b.right x (S.instanceAt x) d v true (by simp [hb,nodes])
    simp [nodeQuery,ha,hb,nodes,h,nodeArc,I]
  · simp [nodeQuery,ha,nodes,nodeArc]
  · simp [nodeQuery,ha,nodes,nodeArc]

private lemma wordBit (t : ℕ) (a : Bits t) (i : Fin t) : bitOf (List.ofFn a) i.val = a i := by
  rw [bitOf_eq_getElem (by simpa using i.isLt),List.getElem_ofFn]

noncomputable def relation (S : Source k) (d t : ℕ) (a b : Text k) : Test k :=
  let ordinary := a.secondTag.neg ⋏ b.secondTag.neg
  let firstMarker := a.secondTag ⋏ a.right.secondTag
  let v := b.right.left
  let m := a.right.right
  let i := m.left
  let g := m.right.left
  let anchor := b.right.right
  let bitIndex := b.right.right.left.length
  let groupCode := g.left.length * (OfNat.ofNat t : Number k) + g.right.length + 1
  (ordinary ⋏ nodeQuery S d a.right.left v ⋏ b.right.right.right.bit a.right.right.left.length) ⋎
    (firstMarker ⋏ b.secondTag.neg ⋏
      ((v.secondTag.neg ⋏ v.right.same (endWord d i false) ⋏ b.right.right.right.bit g.left.length) ⋎
      (v.secondTag ⋏ i.same v.right ⋏ groupCode.testBit bitIndex))) ⋎
    (firstMarker ⋏ b.secondTag ⋏ b.right.secondTag.neg ⋏ usesQuery d i anchor.left ⋏ m.right.right.bit anchor.right.length)

theorem relation_at (S : Source k) (x : X) (d t : ℕ) (a b : Text k) (u v : Vertex (template (S.instanceAt x)) d t)
    (ha : a.val x = (vertices d t).code (S.instanceAt x) u) (hb : b.val x = (vertices d t).code (S.instanceAt x) v) :
    (relation S d t a b).val x ↔ edge u v := by
  classical
  let I := S.instanceAt x
  rcases u with ⟨u,i,f⟩ | (⟨q,j⟩|⟨l,g,m⟩) <;>
    rcases v with ⟨v,j,h⟩ | (⟨c,j⟩|⟨r,h,n⟩)
  · have n := node_at S x d a.right.left b.right.left u v (by simp [ha,vertices]) (by simp [hb,vertices])
    simp [relation,ha,hb,vertices,n,smallFin,words,wordBit,edge]
  all_goals try solve | simp [relation,ha,hb,vertices,edge]
  · rcases v with v | v
    · have e := end_at a.right.right.left x (S.instanceAt x) d l false (by simp [ha,vertices])
      simp [relation,ha,hb,vertices,nodes,groups,smallFin,words,wordBit,e,I,edge]
    · simp [relation,ha,hb,vertices,nodes,groups,smallFin,Number.testBit,OfNat.ofNat,edge,code]
  · have lq := uses_at a.right.right.left b.right.right.left x (S.instanceAt x) d l c
      (by simp [ha,vertices]) (by simp [hb,vertices])
    simp [relation,ha,hb,vertices,smallFin,words,wordBit,lq,edge]

noncomputable def adjacent (S : Source k) (d t : ℕ) (a b : Text k) : Test k :=
  (a.same b).neg ⋏ (relation S d t a b ⋎ relation S d t b a)

theorem adjacent_at (S : Source k) (x : X) (d t : ℕ) (a b : Text k) (u v : Vertex (template (S.instanceAt x)) d t)
    (ha : a.val x = (vertices d t).code (S.instanceAt x) u) (hb : b.val x = (vertices d t).code (S.instanceAt x) v) :
    (adjacent S d t a b).val x ↔ (graph (template (S.instanceAt x)) d t).Adj u v := by
  rw [graph,SimpleGraph.fromRel_adj]
  exact and_congr (not_congr (by simp [ha,hb]))
    (or_congr (relation_at S x d t a b u v ha hb) (relation_at S x d t b a v u hb ha))

noncomputable def nearQuery (S : Source k) (d : ℕ) (i : Text k) (j : Number k) :=
  inBag S d (endWord d i false) j ⋎ inBag S d (endWord d i true) j

lemma near_at (S : Source k) (x : X) (d : ℕ) (i : Text k) (j : Number k) (b : Interval (template (S.instanceAt x)) d)
    (h : i.val x = (intervals d).code (S.instanceAt x) b) :
    (nearQuery S d i j).val x ↔ near (ExpandedBags.here (S.instanceAt x) d (j.val x)) b := by
  apply or_congr <;> apply bag_at <;> exact end_at i x _ d b _ h

noncomputable def liftQuery (S : Source k) (d : ℕ) (a : Text k) (j : Number k) : Test k :=
  a.secondTag.select (a.right.secondTag.neg ⋎ nearQuery S d a.right.right.left j)
    (a.right.left.secondTag.select (nearQuery S d a.right.left.right j) (inBag S d a.right.left.right j))

theorem lift_at (S : Source k) (x : X) (d t : ℕ) (a : Text k) (j : Number k) (v : Vertex (template (S.instanceAt x)) d t)
    (h : a.val x = (vertices d t).code (S.instanceAt x) v) :
    (liftQuery S d a j).val x ↔ v ∈ bag (ExpandedBags.here (S.instanceAt x) d (j.val x)) := by
  classical
  simp only [bag,Finset.mem_filter,Finset.mem_univ,true_and]
  rcases v with ⟨(u|i),b,s⟩ | (⟨c,l⟩|⟨i,g,s⟩)
  · have hu := bag_at S x d a.right.left.right j u (by simp [h,vertices,nodes])
    simp [liftQuery,h,vertices,nodes,hu,occurs]
  · have hi := near_at S x d a.right.left.right j i (by simp [h,vertices,nodes])
    simp [liftQuery,h,vertices,nodes,hi,occurs]
  · simp [liftQuery,h,vertices,occurs]
  · have hi := near_at S x d a.right.right.left j i (by simp [h,vertices])
    simp [liftQuery,h,vertices,hi,occurs]

end Lax833301Proofs.MatrixEntries
