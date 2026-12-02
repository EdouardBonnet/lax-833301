import Lax833301Proofs.LabelQueries

namespace Lax833301Proofs.ScheduleQueries

open Lax434930.PolynomialTime Lax323828Proofs.PCPFoundation.Complexity
open Lax833301 Lax833301.Schedules Lax833301.ThreePartition Lax833301.Tracks Lax833301.Expansion
open MatrixQueries GraphDomains LabelQueries
open scoped LabelQueries

variable {X : Type} {k : X → Word}

@[simp] lemma event_base (I : Instance) (b : Bool) : (events 0).code I b = [b] := rfl
@[simp] lemma event_fixed (I : Instance) (d : ℕ) (v : (template I).Fixed) :
    (events (d+1)).code I (.inl v) = pair [false] (fixed.code I v) := rfl
@[simp] lemma event_child (I : Instance) (d : ℕ) (p : (template I).Probe) (v : Event (template I) d) :
    (events (d+1)).code I (.inr (p,v)) = pair [true] (pair (probes.code I p) ((events d).code I v)) := rfl
@[simp] lemma interval_host (I : Instance) (d : ℕ) (b : (template I).Blocker) :
    (intervals (d+1)).code I (.inl b) = pair [false] (blockers.code I b) := rfl
@[simp] lemma interval_child (I : Instance) (d : ℕ) (p : (template I).Probe) (b : Interval (template I) d) :
    (intervals (d+1)).code I (.inr (p,b)) = pair [true] (pair (probes.code I p) ((intervals d).code I b)) := rfl

@[simp] theorem code_inj {A : Instance → Type} (D : Dom A) (I : Instance) (a b : A I) :
    D.code I a = D.code I b ↔ a = b := (D.injective I).eq_iff

def terminalWord : ℕ → Bool → Word
  | 0,b => [b]
  | _+1,b => pair [false] (pair [false] (List.replicate b.toNat true))

lemma terminal_code (I : Instance) (d : ℕ) (b : Bool) :
    (events d).code I (terminal (template I) d b) = terminalWord d b := by
  cases d <;> cases b <;> rfl

def parent (I : Instance) (d : ℕ) : Event (template I) (d+1) → (template I).Event
  | .inl v => .inl v
  | .inr (p,_) => .inr p

@[simp] lemma parent_port (I : Instance) (d : ℕ) (p : (template I).Event) (b : Bool) :
    parent I d (port (template I) d p b) = p := by cases p <;> rfl

noncomputable def host (a : Text k) : Q k :=
  select a.secondTag (readProbe a.right.left) (readFixed a.right)

lemma host_at (a : Text k) (x : X) (I : Instance) (d : ℕ) (e : Event (template I) (d+1))
    (v : a.val x = (events (d+1)).code I e) :
    value (host a) x = view (TrackStructure.tag I (parent I d e)) := by
  classical
  rcases e with f | ⟨p,c⟩
  · have h := fixed_at a.right x I f (by simp [v])
    simpa [host,v,parent,TrackStructure.tag,Sum.elim] using h
  · have h := probe_at a.right.left x I p (by simp [v])
    simpa [host,v,parent,TrackStructure.tag,Sum.elim] using h

def atPort (d : ℕ) (a : Text k) (side : Bool) : Test k :=
  a.secondTag.neg ⋎ (a.right.right.same (.literal (terminalWord d side)))

lemma port_at (a : Text k) (x : X) (I : Instance) (d : ℕ) (e : Event (template I) (d+1)) (side : Bool)
    (v : a.val x = (events (d+1)).code I e) :
    (atPort d a side).val x ↔ e = port (template I) d (parent I d e) side := by
  rcases e with f | ⟨p,c⟩
  · simp [atPort,v,parent,port] <;> rfl
  · simp [atPort,v,parent,port,←terminal_code I d side]
    exact ⟨fun h => congrArg (fun y => Sum.inr (p,y)) h,fun h => congrArg Prod.snd (Sum.inr.inj h)⟩

def internal (I : Instance) (d : ℕ) : Event (template I) (d+1) → Event (template I) (d+1) → Prop
  | .inr (p,v),.inr (q,w) => p = q ∧ arc (template I) d v w
  | _,_ => False

private lemma internal_iff (I : Instance) (d : ℕ) (a b : Event (template I) (d+1)) :
    internal I d a b ↔ ∃ p v w, arc (template I) d v w ∧ a = .inr (p,v) ∧ b = .inr (p,w) := by
  rcases a with f | ⟨p,v⟩ <;> rcases b with g | ⟨q,w⟩ <;> simp [internal] <;> grind

lemma arc_iff (I : Instance) (d : ℕ) (a b : Event (template I) (d+1)) :
    arc (template I) (d+1) a b ↔
      ((template I).arc (parent I d a) (parent I d b) ∧
        a = port (template I) d (parent I d a) true ∧ b = port (template I) d (parent I d b) false) ∨ internal I d a b := by
  rw [arc,internal_iff]
  apply or_congr_left
  constructor
  · rintro ⟨u,v,h,rfl,rfl⟩; simpa only [parent_port,eq_self,and_self,and_true] using h
  · rintro ⟨h,h₁,h₂⟩; exact ⟨_,_,h,h₁,h₂⟩

noncomputable def arcQuery (S : Source k) : ℕ → Text k → Text k → Test k
  | 0,a,b => a.flag.neg ⋏ b.flag
  | d+1,a,b =>
    (adjacent S (host a) (host b) ⋏ atPort d a true ⋏ atPort d b false) ⋎
    (a.secondTag ⋏ b.secondTag ⋏ a.right.left.same b.right.left ⋏ arcQuery S d a.right.right b.right.right)

theorem arc_at (S : Source k) (x : X) (d : ℕ) (a b : Text k)
    (u v : Event (template (S.instanceAt x)) d)
    (a₁ : a.val x = (events d).code (S.instanceAt x) u) (b₁ : b.val x = (events d).code (S.instanceAt x) v) :
    (arcQuery S d a b).val x ↔ arc (template (S.instanceAt x)) d u v := by
  classical
  let I := S.instanceAt x
  induction d generalizing a b with
  | zero => cases u <;> cases v <;> simp [arcQuery,arc,a₁,b₁] <;> exact ⟨rfl,rfl⟩
  | succ d ih =>
    rw [arc_iff]; simp only [arcQuery,either_val,both_val]
    apply or_congr
    · exact and_congr (adjacent_at S _ _ _ _ _ (host_at _ x I d u a₁) (host_at _ x I d v b₁))
        (and_congr (port_at _ x I d u _ a₁) (port_at _ x I d v _ b₁))
    · rcases u with f | ⟨p,u⟩ <;> rcases v with g | ⟨q,v⟩
      all_goals try solve | simp [internal,tag_val,a₁,b₁]
      have childProof := ih a.right.right b.right.right u v (by simp [a₁]) (by simp [b₁])
      simp [internal,tag_val,a₁,b₁,childProof]
      exact fun _ => (probes.injective _).eq_iff

noncomputable def endWord : ℕ → Text k → Bool → Text k
  | 0,_,side => .literal [side]
  | d+1,i,side =>
    i.secondTag.text (i.right.left.pair (endWord d i.right.right side)).inr
      ((i.right.pair (.literal [side])).inr.inr.inl)

theorem end_at (i : Text k) (x : X) (I : Instance) (d : ℕ) (b : Interval (template I) d) (s : Bool)
    (v : i.val x = (intervals d).code I b) :
    (endWord d i s).val x = (events d).code I (Expansion.endpoint (template I) d b s) := by
  classical
  induction d generalizing i with
  | zero => rfl
  | succ d ih =>
    rcases b with b | ⟨p,b⟩
    · have endcode : (events (d+1)).code I (Expansion.endpoint (template I) (d+1) (.inl b) s) =
          pair [false] (pair [true] (pair [true] (pair (blockers.code I b) [s]))) := by cases s <;> rfl
      rw [endcode]; simp [endWord,v]
    · have childProof := ih i.right.right b (by simp [v])
      simp [endWord,v,Expansion.endpoint,childProof]

noncomputable def blockerKind (s : Text k) : Number k :=
  let a := readBlocker s 0
  (a.kind ≐ 6).number 2 ((a.kind ≐ 8).number (3+a.second) ((a.first%2 ≐ 0).number 1 0))

noncomputable def probeKind (s : Text k) : Number k :=
  let a := readProbe s
  (a.kind ≐ 12).number 2 ((a.kind ≐ 13).number
    (3+(2*((a.second+1)%2)+(a.first.testBit a.second).number 1 0)) ((a.second%2 ≐ 0).number 0 1))

lemma blockerKind_at (s : Text k) (x : X) (I : Instance) (b : Blocker I) (v : s.val x = blockers.code I b) :
    (blockerKind s).val x = (color b).val := by
  classical
  have h := blocker_at s x I b false 0 v rfl
  have hk := congrArg Fields.kind h; have hu := congrArg Fields.first h; have hr := congrArg Fields.second h
  dsimp only [value] at hk hu hr
  simp only [blockerKind,branchN_val,same_val,add_val,mod_val,hk,hu,hr]
  rcases b with i | (⟨u,r⟩|j)
  · rfl
  · simp [Tracks.endpoint,view,color,nameKind,OfNat.ofNat]
  · change (if (10 : ℕ) = 6 then 2 else if (10 : ℕ) = 8 then 3+0 else if j.val%2=0 then 1 else 0) =
      (if j.val%2=0 then (1 : Kind) else 0).val
    by_cases even : j.val%2=0 <;> simp [even]

lemma probeKind_at (s : Text k) (x : X) (I : Instance) (p : Probe I) (v : s.val x = probes.code I p) :
    (probeKind s).val x = (test p).val := by
  classical
  have h := probe_at s x I p v
  have hk := congrArg Fields.kind h; have hu := congrArg Fields.first h; have hr := congrArg Fields.second h
  dsimp only [value] at hk hu hr
  simp only [probeKind,branchN_val,same_val,add_val,mod_val,mul_val,number_val,Number.testBit,hk,hu,hr,OfNat.ofNat]
  rcases p with j | (⟨i,u⟩|⟨i,l⟩)
  · rfl
  · cases e : i.val.testBit u.val <;> simp [probeLabel,view,test,nameKind,e]
  · by_cases even : l.val % 2 = 0 <;> simp [probeLabel,view,test,even]

noncomputable def usesQuery : ℕ → Text k → Text k → Test k
  | 0,_,_ => (0 : Number k) ≐ 0
  | d+1,i,q => i.secondTag.select
    ((probeKind i.right.left ≐ q.left.length) ⋏ usesQuery d i.right.right q.right)
    (blockerKind i.right ≐ q.left.length)

theorem uses_at (i q : Text k) (x : X) (I : Instance) (d : ℕ) (b : Interval (template I) d) (c : Coord d)
    (v : i.val x = (intervals d).code I b) (w : q.val x = (coords d).code I c) :
    (usesQuery d i q).val x ↔ uses (template I) d b c := by
  classical
  induction d generalizing i q with
  | zero => exact iff_of_true rfl trivial
  | succ d ih =>
    rcases c with ⟨r,c⟩
    have hq : q.left.length.val x = r.val := by simp [w,coords,smallFin]
    rcases b with b | ⟨p,b⟩
    · have hb := blockerKind_at i.right x I b (by simp [v])
      change _ ↔ color b = r
      simp only [usesQuery,select_val,tag_val,v,interval_host,pairFst_pair,List.cons.injEq,
        Bool.false_eq_true,false_and,if_false,same_val,hq,hb,Fin.ext_iff]
    · have hp := probeKind_at i.right.left x I p (by simp [v])
      have hc := ih i.right.right q.right b c (by simp [v]) (by simp [w,coords])
      change _ ↔ test p = r ∧ uses (template I) d b c
      simp only [usesQuery,select_val,tag_val,v,interval_child,pairFst_pair,if_true,both_val,
        same_val,hq,hp,hc,Fin.ext_iff]

end Lax833301Proofs.ScheduleQueries
