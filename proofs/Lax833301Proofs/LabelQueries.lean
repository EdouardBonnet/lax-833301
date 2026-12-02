import Lax833301Proofs.MatrixQueries
import Mathlib.Data.Nat.Bitwise

namespace Lax833301Proofs.LabelQueries

open Lax434930.PolynomialTime Lax323828Proofs.PCPFoundation.Complexity
open Lax833301 Lax833301.ThreePartition Lax833301.Tracks Lax833301.Schedules
open Enumeration MatrixQueries GraphDomains TrackStructure

variable {X : Type} {k : X → Word}

@[simp] theorem sum_left {A C : Instance → Type} (D : Dom A) (E : Dom C) (I a) :
    (Enumeration.sum D E).code I (.inl a) = pair [false] (D.code I a) := rfl
@[simp] theorem sum_right {A C : Instance → Type} (D : Dom A) (E : Dom C) (I c) :
    (Enumeration.sum D E).code I (.inr c) = pair [true] (E.code I c) := rfl
@[simp] theorem product {A C : Instance → Type} (D : Dom A) (E : Dom C) (I) (p : A I × C I) :
    (Enumeration.prod D E).code I p = pair (D.code I p.1) (E.code I p.2) := rfl
@[simp] theorem fin_code (n : Instance → ℕ) (h : WordTables.Reads Instance.bits n) (I a) :
    (finite n h).code I a = List.replicate a.val true := rfl
@[simp] theorem flag_code (I : Instance) (v : Bool) : flags.code I v = [v] := rfl
@[simp] theorem letter_code (I : Instance) (p : (i : Fin (items I)) × Fin (2*I.size i)) :
    letters.code I p = pair (List.replicate p.1.val true) (List.replicate p.2.val true) := rfl

/-- The constructor number distinguishes openings from closings. The other
two fields are the indices appearing in the track label. -/
structure Fields (α : Type) where
  kind : α
  first : α
  second : α
  deriving DecidableEq

def view : Label → Fields ℕ
  | .entry => ⟨0,0,0⟩ | .exit => ⟨1,0,0⟩ | .gate => ⟨2,0,0⟩ | .collector => ⟨3,0,0⟩
  | .stage u c => ⟨4+c.toNat,u,0⟩
  | .item i c => ⟨6+c.toNat,i,0⟩
  | .name u r c => ⟨8+c.toNat,u,r⟩
  | .slot v c => ⟨10+c.toNat,v,0⟩
  | .boundary j => ⟨12,j,0⟩
  | .bit i u => ⟨13,i,u⟩ | .letter i v => ⟨14,i,v⟩

abbrev Q (k : X → Word) := Fields (Number k)
def value (a : Q k) (x : X) : Fields ℕ := ⟨a.kind.val x,a.first.val x,a.second.val x⟩

noncomputable def select (p : Test k) (a b : Q k) : Q k :=
  ⟨p.number a.kind b.kind,p.number a.first b.first,p.number a.second b.second⟩

@[simp] theorem select_at (p : Test k) (a b : Q k) (x : X) [Decidable (p.val x)] :
    value (select p a b) x = if p.val x then value a x else value b x := by
  by_cases h : p.val x <;> simp [value,select,h]

noncomputable def readBlocker (s : Text k) (close : Number k) : Q k :=
  select s.secondTag (select s.right.secondTag
    ⟨10+close,s.right.right.length,0⟩
    ⟨8+close,s.right.right.left.length,s.right.right.right.length⟩)
    ⟨6+close,s.right.length,0⟩

noncomputable def readFixed (s : Text k) : Q k :=
  let p := s.right.right
  let close := p.right.flag.number 1 0
  select s.secondTag (select s.right.secondTag (readBlocker p.left close) ⟨4+close,p.left.length,0⟩)
    ⟨s.right.length,0,0⟩

noncomputable def readProbe (s : Text k) : Q k :=
  let p := s.right.right
  select s.secondTag (select s.right.secondTag ⟨14,p.left.length,p.right.length⟩
    ⟨13,p.left.length,p.right.length⟩) ⟨12,s.right.length,0⟩

lemma blocker_at (s : Text k) (x : X) (I : Instance) (b : Blocker I) (c : Bool) (n : Number k)
    (hs : s.val x = blockers.code I b) (hc : n.val x = c.toNat) :
    value (readBlocker s n) x = view (Tracks.endpoint b c) := by
  classical
  rcases b with i | (⟨u,r⟩|v) <;>
    simp [readBlocker,value,select,hs,hc,blockers,item,nameRow,slot,smallFin,Tracks.endpoint,view,OfNat.ofNat]

lemma fixed_at (s : Text k) (x : X) (I : Instance) (v : Fixed I) (hs : s.val x = fixed.code I v) :
    value (readFixed s) x = view (fixedLabel v) := by
  classical
  rcases v with j | (⟨u,c⟩|⟨b,c⟩)
  · have ht : ¬s.secondTag.val x := by simp [hs,fixed]
    have len : s.right.length.val x = j.val := by simp [hs,fixed,smallFin]
    rw [readFixed,select_at,if_neg ht]
    change (⟨s.right.length.val x,0,0⟩ : Fields ℕ) = _
    rw [len]; fin_cases j <;> rfl
  · cases c <;> simp [readFixed,value,select,hs,fixed,stage,fixedLabel,view,OfNat.ofNat]
  · have e : s.right.right.left.val x = blockers.code I b := by simp [hs,fixed]
    have h : (s.right.right.right.flag.number 1 0).val x = c.toNat := by cases c <;> simp [hs,fixed,OfNat.ofNat]
    simpa only [readFixed,select_at,tag_val,hs,fixed,sum_right,pairFst_pair,right_val,pairSnd_pair,if_true,fixedLabel] using
      blocker_at s.right.right.left x I b c _ e h

lemma probe_at (s : Text k) (x : X) (I : Instance) (v : Probe I) (hs : s.val x = probes.code I v) :
    value (readProbe s) x = view (probeLabel v) := by
  classical
  rcases v with j | (⟨i,u⟩|⟨i,v⟩) <;>
    simp [readProbe,value,select,hs,probes,boundary,item,name,probeLabel,view,OfNat.ofNat]

scoped infixr:34 " ⋏ " => Test.both
scoped infixr:30 " ⋎ " => Test.either
scoped infix:50 " ≐ " => Number.same

noncomputable def toggle (a : Number k) := (a%2 ≐ 0).number (a+1) (a-1)

@[simp] theorem toggle_at (a : Number k) (x : X) : (toggle a).val x = a.val x ^^^ 1 := by
  classical
  by_cases h : a.val x % 2 = 0
  · simp [toggle,h,Nat.xor_one_of_even (Nat.even_iff.mpr h),OfNat.ofNat]
  · have odd : Odd (a.val x) := Nat.odd_iff.mpr (by omega)
    simp [toggle,h,Nat.xor_one_of_odd odd,OfNat.ofNat]

noncomputable def cross (S : Source k) (u r : Number k) :=
  (r/2 ≐ (u%S.h+1)%2).number (toggle r) r

noncomputable def binTest (S : Source k) (j v : Number k) : Test k :=
  (0 : Number k).lt j ⋏ j.lt S.n ⋏ (j%3 ≐ 0) ⋏ (v ≐ 2*(j/3)*S.b)

noncomputable def adjacent (S : Source k) (a b : Q k) : Test k :=
  let u := a.first; let r := a.second
  let v := b.first; let s := b.second
  let matchTags (x y : Number k) := (a.kind ≐ x) ⋏ (b.kind ≐ y)
  (matchTags 0 10 ⋏ (v ≐ 0)) ⋎ (matchTags 0 8 ⋏ (v ≐ 0)) ⋎
  matchTags 2 6 ⋎ matchTags 7 3 ⋎
  (matchTags 3 12 ⋏ (v ≐ S.n)) ⋎ (matchTags 12 2 ⋏ (u ≐ 0)) ⋎
  (matchTags 6 7 ⋏ (u ≐ v)) ⋎ (matchTags 6 13 ⋏ (u ≐ v) ⋏ (s ≐ 0)) ⋎
  (matchTags 13 13 ⋏ (u ≐ v) ⋏ (s ≐ r+1)) ⋎
  (matchTags 13 14 ⋏ (u ≐ v) ⋏ (r+1 ≐ S.h) ⋏ (s ≐ 0)) ⋎
  (matchTags 14 14 ⋏ (u ≐ v) ⋏ (s ≐ r+1)) ⋎
  (matchTags 14 7 ⋏ (u ≐ v) ⋏ (r+1 ≐ 2*S.size u)) ⋎
  (matchTags 8 12 ⋏ (u ≐ 0) ⋏ (v ≐ 0)) ⋎
  (matchTags 12 9 ⋏ (u ≐ S.n) ⋏ (v ≐ S.stages)) ⋎ (matchTags 9 1 ⋏ (u ≐ S.stages)) ⋎
  (matchTags 8 9 ⋏ (((u ≐ v) ⋏ (r ≐ s)) ⋎ ((u ≐ v+1) ⋏ (s ≐ cross S v r)))) ⋎
  (matchTags 4 8 ⋏ (v ≐ u+1)) ⋎ (matchTags 4 9 ⋏ (v ≐ u)) ⋎
  (matchTags 8 5 ⋏ (u ≐ v+1)) ⋎ (matchTags 9 5 ⋏ (u ≐ v)) ⋎
  (matchTags 5 4 ⋏ (v ≐ u+1) ⋏ (v%S.h ≐ 0).neg) ⋎
  (matchTags 12 4 ⋏ (v ≐ u*S.h)) ⋎ (matchTags 5 12 ⋏ (u+1 ≐ v*S.h)) ⋎
  (matchTags 10 12 ⋏ (((u ≐ 0) ⋏ (v ≐ 0)) ⋎ binTest S v u)) ⋎
  (matchTags 12 11 ⋏ (((u ≐ S.n) ⋏ (v+1 ≐ S.slots)) ⋎ binTest S u (v+1))) ⋎
  (matchTags 11 1 ⋏ (u+1 ≐ S.slots)) ⋎ (matchTags 10 10 ⋏ (u ≐ 0) ⋏ (v ≐ 1)) ⋎
  (matchTags 10 11 ⋏ ((u ≐ v) ⋎ (u ≐ v+1))) ⋎
  (matchTags 11 10 ⋏ (v ≐ u+2)) ⋎ (matchTags 11 11 ⋏ (v ≐ u+1) ⋏ (v+1 ≐ S.slots))

set_option maxRecDepth 3000 in
set_option maxHeartbeats 1400000 in
theorem adjacent_at (S : Source k) (a b : Q k) (x : X) (l r : Label)
    (ha : value a x = view l) (hb : value b x = view r) :
    (adjacent S a b).val x ↔ precedes (S.instanceAt x) l r := by
  classical
  have ak : a.kind.val x = (view l).kind := congrArg Fields.kind ha
  have au : a.first.val x = (view l).first := congrArg Fields.first ha
  have ar : a.second.val x = (view l).second := congrArg Fields.second ha
  have bk : b.kind.val x = (view r).kind := congrArg Fields.kind hb
  have bv : b.first.val x = (view r).first := congrArg Fields.first hb
  have bs : b.second.val x = (view r).second := congrArg Fields.second hb
  simp only [adjacent,binTest,cross,either_val,both_val,same_val,lt_val,neg_val,branchN_val,toggle_at,
    number_val,add_val,mul_val,div_val,mod_val,Source.n,Source.h,Source.b,Source.stages,Source.slots,Source.size,
    ak,au,ar,bk,bv,bs,OfNat.ofNat]
  cases l <;> cases r <;> (repeat' cases_type Bool) <;>
    simp [view,precedes,binBoundary,crossed]

end Lax833301Proofs.LabelQueries
