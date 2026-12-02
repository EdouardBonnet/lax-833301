import Lax228581Proofs.Main
import Mathlib.Tactic

namespace Lax833301Proofs.CutSequence

open Lax228581.TwinWidth

variable {V K H : Type} [Fintype V] [DecidableEq V]

noncomputable def labels {X : Type} (f : V → X) : Finset X := by
  classical exact Finset.univ.image f

noncomputable def block {X : Type} (f : V → X) (k : X) : Finset V := by
  classical exact Finset.univ.filter fun v => f v = k

noncomputable def bags {X : Type} (f : V → X) := (labels f).image (block f)

@[simp] lemma mem_labels {f : V → K} {k : K} : k ∈ labels f ↔ ∃ v, f v = k := by
  classical simp [labels]

@[simp] lemma mem_block {f : V → K} {k : K} {v : V} : v ∈ block f k ↔ f v = k := by
  classical simp [block]

lemma mem_bags {f : V → K} {A : Finset V} : A ∈ bags f ↔ ∃ v, block f (f v) = A := by
  classical simp [bags]

def Refines {X Y : Type} (f : V → X) (g : V → Y) := ∀ ⦃x y⦄, f x = f y → g x = g y

lemma same_bags {f : V → K} {g : V → H} (h : Refines f g) (h' : Refines g f) : bags f = bags g := by
  have e (v : V) : block f (f v) = block g (g v) := by ext x; simp only [mem_block]; exact ⟨fun e => h e,fun e => h' e⟩
  ext A; simp only [mem_bags,e]

abbrev Safe (G : SimpleGraph V) (w : ℕ) (P : Finset (Finset V)) :=
  ∀ A ∈ P, redDegree G P A ≤ w

def Merge (P Q : Finset (Finset V)) := ∃ A ∈ P, ∃ B ∈ P, A ≠ B ∧
  Q = insert (A ∪ B) ((P.erase A).erase B)

inductive Path (G : SimpleGraph V) (w : ℕ) :
    Finset (Finset V) → Finset (Finset V) → Prop
  | nil {P} : Safe G w P → Path G w P P
  | cons {P Q R} : Safe G w P → Merge P Q → Path G w Q R → Path G w P R

lemma Path.trans {G : SimpleGraph V} {w : ℕ} {P Q R : Finset (Finset V)}
    (a : Path G w P Q) (b : Path G w Q R) : Path G w P R := by
  induction a with | nil => exact b | cons hs hm _ ih => exact .cons hs hm (ih b)

private lemma family {G : SimpleGraph V} {w : ℕ} {P Q : Finset (Finset V)} (p : Path G w P Q) :
    ∃ n : ℕ, ∃ F : ℕ → Finset (Finset V), F 0 = P ∧ F n = Q ∧
      (∀ i < n, Merge (F i) (F (i+1))) ∧ ∀ i ≤ n, Safe G w (F i) := by
  induction p with
  | nil hs => exact ⟨0,fun _ => _,rfl,rfl,fun _ h => by omega,fun _ _ => hs⟩
  | @cons P M Q hs hm _ ih =>
    obtain ⟨n,F,first,last,steps,safe⟩ := ih
    refine ⟨n+1,(fun i => Nat.casesOn i P F),rfl,last,?_,?_⟩
    · intro i h; cases i with
      | zero => change Merge P (F 0); rwa [first]
      | succ i => exact steps i (by omega)
    · intro i h; cases i with
      | zero => exact hs
      | succ i => exact safe i (by omega)

lemma upper {G : SimpleGraph V} {w : ℕ} {P : Finset (Finset V)}
    (p : Path G w (singletonPartition V) P) (last : P.card ≤ 1) :
    HasTwinWidthAtMost G w := by
  obtain ⟨n,F,h₁,h₂,steps,safe⟩ := family p
  exact ⟨⟨n,F,h₁,h₂ ▸ last,steps,fun i h _ => safe i h _⟩⟩

private lemma smooth_step (f : V → K) (a b : V) (ne : f a ≠ f b) :
    ∃ h : V → K, Refines f h ∧
      (∀ {Y : Type} (g : V → Y), Refines f g → g a = g b → Refines h g) ∧
      Merge (bags f) (bags h) ∧ (labels h).card < (labels f).card := by
  classical
  let h (v : V) := if f v = f b then f a else f v
  have ha : h a = f a := by simp [h,ne]
  have hb : h b = f a := by simp [h]
  have key_ne (x : V) : h x ≠ f b := by dsimp [h]; split <;> simp_all
  have sep : block f (f a) ≠ block f (f b) := fun e =>
    ne (mem_block.mp (e ▸ (mem_block.mpr (rfl : f a = f a))))
  have union : block h (f a) = block f (f a) ∪ block f (f b) := by
    ext x; simp only [mem_block,Finset.mem_union]; dsimp [h]; split <;> simp_all
  have same (v : V) (va : f v ≠ f a) (vb : f v ≠ f b) : block h (f v) = block f (f v) := by
    ext x; simp only [mem_block]; dsimp [h]; split <;> simp_all [Ne.symm va,Ne.symm vb]
  refine ⟨h,(fun {x y} e => by dsimp [h]; rw [e]),?_,?_,?_⟩
  · intro Y g fg ab x y e
    dsimp [h] at e
    split_ifs at e with xb yb yb
    · exact (fg xb).trans (fg yb).symm
    · exact (fg xb).trans (ab.symm.trans (fg e))
    · exact (fg e).trans (ab.trans (fg yb).symm)
    · exact fg e
  · refine ⟨_,mem_bags.mpr ⟨a,rfl⟩,_,mem_bags.mpr ⟨b,rfl⟩,sep,?_⟩
    ext A; constructor
    · intro hA; obtain ⟨v,rfl⟩ := mem_bags.mp hA
      by_cases va : f v = f a
      · have eq : h v = f a := (show Refines f h from fun {x y} e => by dsimp [h]; rw [e]) va |>.trans ha
        rw [eq,union]; exact Finset.mem_insert_self _ _
      by_cases vb : f v = f b
      · have eq : h v = f a := by simp [h,vb]
        rw [eq,union]; exact Finset.mem_insert_self _ _
      have eq : h v = f v := by simp [h,vb]
      rw [eq,same v va vb]
      have diff (x : V) (d : f v ≠ f x) : block f (f v) ≠ block f (f x) := fun eq =>
        d (mem_block.mp (eq ▸ (mem_block.mpr (rfl : f v = f v))))
      exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨diff b vb,Finset.mem_erase.mpr ⟨diff a va,mem_bags.mpr ⟨v,rfl⟩⟩⟩)
    · intro hm; rcases Finset.mem_insert.mp hm with rfl|hm
      · exact mem_bags.mpr ⟨a,ha ▸ union⟩
      obtain ⟨nb,h₁⟩ := Finset.mem_erase.mp hm
      obtain ⟨na,hh⟩ := Finset.mem_erase.mp h₁
      obtain ⟨v,rfl⟩ := mem_bags.mp hh
      have va : f v ≠ f a := fun e => na (congrArg _ e)
      have vb : f v ≠ f b := fun e => nb (congrArg _ e)
      exact mem_bags.mpr ⟨v,by rw [show h v = f v by simp [h,vb],same v va vb]⟩
  · have sub : labels h ⊆ (labels f).erase (f b) := by
      intro k hk; obtain ⟨v,rfl⟩ := mem_labels.mp hk
      refine Finset.mem_erase.mpr ⟨key_ne v,mem_labels.mpr ?_⟩
      dsimp [h]; split <;> exact ⟨_,rfl⟩
    exact (Finset.card_le_card sub).trans_lt (Finset.card_erase_lt_of_mem (mem_labels.mpr ⟨b,rfl⟩))

theorem smooth {G : SimpleGraph V} {w : ℕ} (f g : V → K) (fg : Refines f g)
    (safe : ∀ r : V → K, Refines f r → Refines r g → Safe G w (bags r)) :
    Path G w (bags f) (bags g) := by
  classical
  by_cases back : Refines g f
  · rw [same_bags fg back]; exact .nil (safe g fg (fun {_ _} e => e))
  have coll : ∃ a b, g a = g b ∧ f a ≠ f b := by
    by_contra! all; exact back (fun {x y} e => all x y e)
  obtain ⟨a,b,ab,ne⟩ := coll
  obtain ⟨h,fh,factor,merge,less⟩ := smooth_step f a b ne
  exact .cons (safe f (fun {_ _} e => e) fg) merge
    (smooth h g (factor g fg ab) (fun r hr rg => safe r (fun {_ _} e => hr (fh e)) rg))
termination_by (labels f).card

/-- An old label can pay for at most one red neighbor at any intermediate
partition, since each old block stays inside a single intermediate block. -/
theorem charge {G : SimpleGraph V} {f r : V → K} (fr : Refines f r) (x : V) (D : Finset K)
    (hit : ∀ y, r y ≠ r x → ¬ Homogeneous G (block r (r x)) (block r (r y)) →
      ∃ v, r v = r y ∧ f v ∈ D) :
    redDegree G (bags r) (block r (r x)) ≤ D.card := by
  classical
  let recover (k : K) := Finset.univ.filter fun y => ∃ v, f v = k ∧ r y = r v
  have valid (v : V) : recover (f v) = block r (r v) := by
    ext y; simp only [recover,Finset.mem_filter,Finset.mem_univ,true_and,mem_block]
    exact ⟨fun ⟨u,hu,hy⟩ => hy.trans (fr hu),fun h => ⟨v,rfl,h⟩⟩
  let red := (bags r).filter fun B => B ≠ block r (r x) ∧ ¬ Homogeneous G (block r (r x)) B
  have sub : red ⊆ D.image recover := by
    intro B h; obtain ⟨mem,ne,mixed⟩ := Finset.mem_filter.mp h
    obtain ⟨y,rfl⟩ := mem_bags.mp mem
    obtain ⟨v,eq,hd⟩ := hit y (fun e => ne (congrArg _ e)) mixed
    exact Finset.mem_image.mpr ⟨_,hd,(valid v).trans (congrArg _ eq)⟩
  have eq : redDegree G (bags r) (block r (r x)) = red.card := by
    unfold redDegree; rw [← Set.ncard_coe_finset]; congr 1; ext; simp [red]
  rw [eq]; exact (Finset.card_le_card sub).trans Finset.card_image_le

end Lax833301Proofs.CutSequence
