import Lax833301Proofs.ScheduleQueries

namespace Lax833301Proofs.BagQueries

open Lax434930.PolynomialTime Lax323828Proofs.PCPFoundation.Complexity
open Lax833301 Lax833301.Tracks Lax833301.ThreePartition Lax833301.Expansion
open MatrixQueries LabelQueries ScheduleQueries GraphDomains
open scoped LabelQueries

variable {X : Type} {k : X → Word}

def itemStride (S : Source k) : Number k := S.h+2*S.b+4
def trackStride (S : Source k) : Number k := 3*S.h+2*S.b+4
def track (s n i : Number k) := i/n*s+i%n
def nameIndex (S : Source k) := track (trackStride S) (3*S.h)
def sizeIndex (S : Source k) := track (trackStride S) (2*S.b)

noncomputable def last (S : Source k) :=
  (S.n*itemStride S).max ((nameIndex S (S.stages+2)).max (sizeIndex S (S.slots+2)))
def radix (S : Source k) : Number k := 2+S.n+S.h+2*S.b
def capacity (S : Source k) : Number k := 3*((radix S+1)*radix S)+3
noncomputable def length (S : Source k) : ℕ → Number k
  | 0 => 1
  | d+1 => (last S+1)*(capacity S*length S d)

@[simp] lemma last_at (S : Source k) (x : X) : (last S).val x = SkeletonLayout.lastBag (S.instanceAt x) := by
  simp only [last,max_val]; rfl
@[simp] lemma cap_at (S : Source k) (x : X) : (capacity S).val x = ExpandedBags.capacity (S.instanceAt x) := rfl
@[simp] lemma length_at (S : Source k) (x : X) (d : ℕ) :
    (length S d).val x = ExpandedBags.length (S.instanceAt x) d := by
  induction d with
  | zero => rfl
  | succ d ih => simp [length,ExpandedBags.length,ih,OfNat.ofNat]

def side (a : SkeletonLayout.Span) (upper : Bool) := if upper then a.hi else a.lo

noncomputable def hostBound (S : Source k) (a : Q k) (upper : Bool) : Number k :=
  let u := a.first; let j := a.second
  let trackBound := nameIndex S (u*S.h)
  let word := u*itemStride S + (a.kind ≐ 13).number 0 S.h + j
  (a.kind.lt 4).number (if upper then last S else 0) <|
  (a.kind.lt 6).number (if upper then nameIndex S (u+1) else nameIndex S u) <|
  (a.kind.lt 8).number (if upper then (u+1)*itemStride S-1 else u*itemStride S) <|
  (a.kind.lt 10).number (if upper then nameIndex S (u+1) else nameIndex S (u-1)) <|
  (a.kind.lt 12).number (if upper then sizeIndex S (u+2) else sizeIndex S (u-1)) <|
  (a.kind ≐ 12).number trackBound (if upper then word+1 else word)

lemma hostBound_at (S : Source k) (a : Q k) (x : X) (l : Label) (upper : Bool)
    (v : value a x = view l) :
    (hostBound S a upper).val x = side (SkeletonLayout.span (S.instanceAt x) l) upper := by
  classical
  have hk := congrArg Fields.kind v; have hu := congrArg Fields.first v; have hr := congrArg Fields.second v
  dsimp only [value] at hk hu hr
  cases upper <;> simp only [hostBound,side,Bool.false_eq_true,if_false,if_true,branchN_val,last_at,
    same_val,lt_val,add_val,sub_val,mul_val,nameIndex,sizeIndex,track,itemStride,trackStride,div_val,mod_val,
    Source.n,Source.h,Source.b,hk,hu,hr,OfNat.ofNat]
  all_goals cases l <;> (repeat' cases_type Bool) <;>
    simp [view,SkeletonLayout.span,SkeletonLayout.itemsStride,SkeletonLayout.binStride,SkeletonLayout.trackIndex]

noncomputable def probeIndex (S : Source k) (a : Q k) : Number k :=
  (a.kind ≐ 12).number (3*a.first)
    (3*(a.first*radix S+a.second)+(a.kind ≐ 13).number 1 2)

lemma index_at (S : Source k) (a : Q k) (x : X) (p : Probe (S.instanceAt x))
    (v : value a x = view (probeLabel p)) :
    (probeIndex S a).val x = ExpandedBags.index (S.instanceAt x) p := by
  classical
  have hk := congrArg Fields.kind v; have hu := congrArg Fields.first v; have hr := congrArg Fields.second v
  dsimp only [value] at hk hu hr
  simp only [probeIndex,branchN_val,same_val,OfNat.ofNat,add_val,mul_val,hk,hu,hr]
  rcases p with j | (⟨i,u⟩|⟨i,v⟩) <;> simp [probeLabel,view,ExpandedBags.index] <;> exact Or.inl rfl

noncomputable def eventBound (S : Source k) : ℕ → Text k → Bool → Number k
  | 0,_,_ => 0
  | d+1,a,upper =>
    let f := host a
    let lo := hostBound S f false
    let n := capacity S * length S d
    let c := a.right.right
    let term := (c.same (.literal (terminalWord d false))) ⋎ (c.same (.literal (terminalWord d true)))
    let offset := (lo*capacity S+probeIndex S f)*length S d
    (a.secondTag ⋏ term.neg).number (offset + eventBound S d c upper)
      (if upper then (hostBound S f true + 1)*n-1 else lo*n)

theorem bound_at (S : Source k) (x : X) (d : ℕ) (a : Text k) (e : Event (template (S.instanceAt x)) d)
    (upper : Bool) (v : a.val x = (events d).code (S.instanceAt x) e) :
    (eventBound S d a upper).val x = side (ExpandedBags.interval (S.instanceAt x) d e) upper := by
  classical
  let I := S.instanceAt x
  induction d generalizing a with
  | zero => cases upper <;> rfl
  | succ d ih =>
    have h₀ := hostBound_at S _ x _ false (host_at a x I d e v)
    have h₁ := hostBound_at S _ x _ true (host_at a x I d e v)
    rcases e with f | ⟨p,e⟩
    · cases upper <;>
        simp [eventBound,side,ExpandedBags.interval,ExpandedBags.widen,ExpandedBags.block,ExpandedBags.host,
          h₀,h₁,parent,v,OfNat.ofNat]
    · have childProof := ih a.right.right e (by simp [v])
      have idx := index_at S _ x p (host_at a x I d (.inr (p,e)) v)
      have te (b : Bool) : a.right.right.val x = terminalWord d b ↔
          e = terminal (template (S.instanceAt x)) d b := by
        have code : a.right.right.val x = (events d).code (S.instanceAt x) e := by simp [v]
        rw [code,←terminal_code (S.instanceAt x) d b]; exact ((events d).injective _).eq_iff
      let active := a.secondTag ⋏ ((a.right.right.same (.literal (terminalWord d false))) ⋎
        (a.right.right.same (.literal (terminalWord d true)))).neg
      have guard : active.val x ↔ ¬ExpandedBags.IsTerminal (S.instanceAt x) d e := by
        change (a.secondTag.val x ∧ ¬(a.right.right.val x = terminalWord d false ∨
          a.right.right.val x = terminalWord d true)) ↔ _
        rw [te,te]; simp [v,ExpandedBags.IsTerminal]
      by_cases t : ExpandedBags.IsTerminal (S.instanceAt x) d e
      · have no : ¬active.val x := fun h => (guard.mp h) t
        dsimp only [active] at no
        simp only [eventBound,branchN_val,if_neg no,ExpandedBags.interval,if_pos t]
        cases upper <;> simp only [side,if_true,if_false,Bool.false_eq_true,mul_val,add_val,sub_val,
          cap_at,length_at,h₀,h₁,OfNat.ofNat] <;> rfl
      · have yes := guard.mpr t
        dsimp only [active] at yes
        simp only [eventBound,branchN_val,if_pos yes,ExpandedBags.interval,if_neg t]
        cases upper <;> simp only [side,if_true,if_false,Bool.false_eq_true,mul_val,add_val,
          cap_at,length_at,h₀,idx,childProof] <;> rfl

noncomputable def inBag (S : Source k) (d : ℕ) (a : Text k) (j : Number k) : Test k :=
  (eventBound S d a false).le j ⋏ j.le (eventBound S d a true)

lemma bag_at (S : Source k) (x : X) (d : ℕ) (a : Text k) (j : Number k) (e : Event (template (S.instanceAt x)) d)
    (v : a.val x = (events d).code (S.instanceAt x) e) :
    (inBag S d a j).val x ↔ e ∈ ExpandedBags.here (S.instanceAt x) d (j.val x) := by
  rw [ExpandedBags.mem_here]; simp only [inBag,both_val,le_val,bound_at S x d a e _ v]; rfl

end Lax833301Proofs.BagQueries
