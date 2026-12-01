import Lax833301.PathBags
import Mathlib.Tactic

namespace Lax833301Proofs.PathBags

open Lax833301.Schedules Lax833301.Expansion Lax833301.Realization Lax833301.PathBags
open Lax183560.PathDecomposition

private theorem mem_bag {T : Template} {d t : ℕ} {S : Finset (Event T d)} {v : Vertex T d t} :
    v ∈ bag S ↔ occurs S v := by classical simp [bag]

private theorem interval_union {α : Type} [LinearOrder α] {P Q : α → Prop}
    (p : ∀ i j l, i ≤ j → j ≤ l → P i → P l → P j)
    (q : ∀ i j l, i ≤ j → j ≤ l → Q i → Q l → Q j)
    (common : ∃ a, P a ∧ Q a) {i j l : α} (hij : i ≤ j) (hjl : j ≤ l) :
    P i ∨ Q i → P l ∨ Q l → P j ∨ Q j := by
  obtain ⟨a,pa,qa⟩ := common
  rintro (pi|qi) (pl|ql)
  · exact Or.inl (p _ _ _ hij hjl pi pl)
  · exact (le_total j a).elim (fun h => Or.inl (p _ _ _ hij h pi pa))
      (fun h => Or.inr (q _ _ _ h hjl qa ql))
  · exact (le_total j a).elim (fun h => Or.inr (q _ _ _ hij h qi qa))
      (fun h => Or.inl (p _ _ _ h hjl pa pl))
  · exact Or.inr (q _ _ _ hij hjl qi ql)

/--
---
conclusion: Lax833301.PathBags.lift
---
Use the same linear order of bags. An arc edge is covered at a skeleton
edge, and every marker edge is covered at an endpoint bag. For a vertex
belonging to an interval gadget the two occurrence intervals intersect.
-/
theorem lift {T : Template} {d t : ℕ} (D : PathDecomposition (skeleton T d))
    (meet : ∀ i, ∃ j, endpoint T d i false ∈ D.bag j ∧ endpoint T d i true ∈ D.bag j) :
    ∃ P : PathDecomposition (graph T d t),
      ∃ e : Fin D.length ≃o Fin P.length, ∀ j, P.bag (e j) = bag (D.bag j) := by
  classical
  have covering (v : Vertex T d t) : ∃ j, occurs (D.bag j) v := by
    rcases v with ⟨(e|i),_,_⟩ | (⟨q,k⟩|⟨i,g,x⟩)
    · exact D.vertex_mem_bag e
    · obtain ⟨j,h,_⟩ := meet i; exact ⟨j,Or.inl h⟩
    · obtain ⟨j,_⟩ := D.vertex_mem_bag (terminal T d false); exact ⟨j,trivial⟩
    · obtain ⟨j,h,_⟩ := meet i; exact ⟨j,Or.inl h⟩
  have edges {u v : Vertex T d t} (h : edge u v) : ∃ j, occurs (D.bag j) u ∧ occurs (D.bag j) v := by
    rcases u with ⟨(u|i),j,y⟩ | (⟨q,j⟩|⟨i,g,x⟩) <;>
      rcases v with ⟨(v|k),l,z⟩ | (⟨q',l⟩|⟨k,g',z⟩) <;>
      simp only [edge,nodeArc,occurs,false_and] at h ⊢ <;> try contradiction
    · by_cases same : u = v
      · subst v; obtain ⟨j,hj⟩ := D.vertex_mem_bag u; exact ⟨j,hj,hj⟩
      · exact D.edge_mem_bag ⟨same,Or.inl (Or.inl h.1)⟩
    · obtain ⟨r,_,h₂⟩ := meet k
      exact ⟨r,h.1 ▸ h₂,Or.inr h₂⟩
    · obtain ⟨r,h₁,_⟩ := meet i
      exact ⟨r,Or.inl h₁,h.1 ▸ h₁⟩
    · obtain ⟨r,h₁,_⟩ := meet i
      exact ⟨r,Or.inl h₁,h.1 ▸ Or.inl h₁⟩
    · obtain ⟨r,h₁,_⟩ := meet i
      exact ⟨r,Or.inl h₁,trivial⟩
  have convex (u : Event T d) (i j l : Fin D.length) (h : i ≤ j) (h' : j ≤ l)
      (a : u ∈ D.bag i) (b : u ∈ D.bag l) := D.bag_indices_interval u i j l ⟨h,h',a,b⟩
  have localConvex (r : Interval T d) {i j l : Fin D.length} (h : i ≤ j) (h' : j ≤ l) :
      near (D.bag i) r → near (D.bag l) r → near (D.bag j) r :=
    interval_union (convex _) (convex _) (meet r) h h'
  let P : PathDecomposition (graph T d t) := {
    length := D.length, bag := fun j => bag (D.bag j)
    vertex_mem_bag := fun v => (covering v).imp (fun _ h => mem_bag.mpr h)
    edge_mem_bag := by
      intro u v h
      rcases h.2 with h|h
      · obtain ⟨j,a,b⟩ := edges h; exact ⟨j,mem_bag.mpr a,mem_bag.mpr b⟩
      · obtain ⟨j,a,b⟩ := edges h; exact ⟨j,mem_bag.mpr b,mem_bag.mpr a⟩
    bag_indices_interval := by
      rintro v i j l ⟨h,h',a,b⟩
      rw [mem_bag] at a b ⊢
      rcases v with ⟨(u|r),_,_⟩ | (⟨q,k⟩|⟨r,g,x⟩)
      · exact convex u i j l h h' a b
      · exact localConvex r h h' a b
      · trivial
      · exact localConvex r h h' a b }
  exact ⟨P,OrderIso.refl _,fun _ => rfl⟩

private theorem coord_card (d : ℕ) : Fintype.card (Coord d) = 7^d := by
  induction d with
  | zero => exact rfl
  | succ d ih =>
    change Fintype.card (Kind × Coord d) = _
    simp [Kind,ih,pow_succ,Nat.mul_comm]

/--
---
conclusion: Lax833301.PathBags.size
---
Charge each interval meeting a bag to one of its endpoints in that bag.
Each charged interval adds one auxiliary event and $t^2$ marker groups.
The $7^dt$ coordinate vertices occur in every bag.
-/
theorem size {T : Template} {d t : ℕ} (S : Finset (Event T d))
    (separate : Function.Injective (fun p : Interval T d × Bool => endpoint T d p.1 p.2)) :
    (bag (t := t) S).card ≤ sizeBound d t S.card := by
  classical
  let H := Finset.univ.filter (near S)
  have pick (i : H) : ∃ b : Bool, endpoint T d i b ∈ S := by
    obtain a|b := (Finset.mem_filter.mp i.property).2
    · exact ⟨false,a⟩
    · exact ⟨true,b⟩
  choose side atSide using pick
  let charge (i : H) : S := ⟨endpoint T d i (side i),atSide i⟩
  have cinj : Function.Injective charge := fun i k eq =>
    Subtype.ext (congrArg Prod.fst (separate (a₁ := (i.val,side i)) (a₂ := (k.val,side k)) (congrArg Subtype.val eq)))
  have hH : H.card ≤ S.card := by simpa using Fintype.card_le_of_injective charge cinj
  let X := (S × Fin t × Bits t) ⊕ (H × Fin t × Bits t) ⊕ (Coord d × Fin t) ⊕ (H × Group t × Bits t)
  let restore : X → Vertex T d t := fun v => match v with
    | .inl (s,j,x) => .inl (.inl s,j,x)
    | .inr (.inl (i,j,x)) => .inl (.inr i,j,x)
    | .inr (.inr (.inl a)) => .inr (.inl a)
    | .inr (.inr (.inr (i,k,x))) => .inr (.inr (i,k,x))
  have covered (v : bag (t := t) S) : ∃ x, restore x = v.val := by
    obtain ⟨v,hv⟩ := v
    have h := mem_bag.mp hv
    rcases v with ⟨(u|i),j,y⟩ | (⟨q,j⟩|⟨i,k,x⟩)
    · exact ⟨.inl (⟨u,h⟩,j,y),rfl⟩
    · exact ⟨.inr (.inl (⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩⟩,j,y)),rfl⟩
    · exact ⟨.inr (.inr (.inl (q,j))),rfl⟩
    · exact ⟨.inr (.inr (.inr (⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩⟩,k,x))),rfl⟩
  choose pack unpack using covered
  have inj : Function.Injective pack := fun u v e =>
    Subtype.ext ((unpack u).symm.trans ((congrArg restore e).trans (unpack v)))
  have raw := Fintype.card_le_of_injective pack inj
  simp only [X,Fintype.card_coe,Fintype.card_sum,Fintype.card_prod,Bits,Lax833301.Realization.Group,
    Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,coord_card] at raw
  unfold sizeBound
  have aux := Nat.mul_le_mul_right (t * 2^t) hH
  have mark := Nat.mul_le_mul_right (t*t * 2^t) hH
  nlinarith only [raw,aux,mark]

end Lax833301Proofs.PathBags
