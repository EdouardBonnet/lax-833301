import Lax833301Proofs.SerialWindows
import Lax833301Proofs.CutSequence

namespace Lax833301Proofs.SweepOrder

open Lax833301.Schedules Lax833301.Expansion Lax833301.Realization
open SerialWindows CutSequence
open Compression (fiber mark anchor)

variable {T : Template} {d t : ℕ} (O : OrderData T d)

def nodeHour : Node T d → ℕ := Sum.elim O.time O.finish

def Attached (u : Node T d) (i : Interval T d) : Prop :=
  match u with | .inl v => v = endpoint T d i false | .inr j => j = i

include O in
private lemma unique_owner {u : Node T d} {i j : Interval T d} (a : Attached u i) (b : Attached u j) : i=j := by
  cases u with
  | inl v => exact congrArg Prod.fst (O.distinct (a₁ := (i,false)) (a₂ := (j,false)) (a.symm.trans b))
  | inr v => exact a.symm.trans b

noncomputable def owner (u : Node T d) : Option (Interval T d) := by
  classical exact if h : ∃ i, Attached u i then some h.choose else none

include O in
theorem owner_some {u : Node T d} {i : Interval T d} : owner u = some i ↔ Attached u i := by
  classical
  unfold owner; split
  · rename_i h; simp only [Option.some.injEq]
    exact ⟨fun e => e ▸ h.choose_spec,fun h' => unique_owner O h.choose_spec h'⟩
  · rename_i h; simp only [reduceCtorEq,false_iff]; exact fun hi => h ⟨i,hi⟩

theorem attached_hours {u : Node T d} {i : Interval T d} (h : Attached u i) :
    O.onset i ≤ nodeHour O u ∧ nodeHour O u ≤ O.finish i := by
  cases u with
  | inl v => obtain rfl : v = _ := h; exact ⟨le_rfl,(O.duration i).le⟩
  | inr j => obtain rfl : j = i := h; exact ⟨(O.duration _).le,le_rfl⟩

def phase : Vertex T d t → ℕ
  | .inl (.inl _,_,_) => 1
  | .inl (.inr _,_,_) => 2
  | _ => 0

def when : Vertex T d t → ℕ
  | .inl (u,_,_) => nodeHour O u
  | .inr (.inl _) => 0
  | .inr (.inr (i,_,_)) => O.onset i

noncomputable abbrev population (T : Template) (d t : ℕ) := Fintype.card (Vertex T d t)
noncomputable abbrev stride (T : Template) (d t : ℕ) := population T d t + 1
noncomputable def index (v : Vertex T d t) := (Fintype.equivFin _ v).val

noncomputable def stamp (v : Vertex T d t) :=
  (3*when O v + phase v) * stride T d t + (index v + 1)

noncomputable def hour (T : Template) (d t c : ℕ) := c/(3 * stride T d t)

lemma index_lt (v : Vertex T d t) : index v < population T d t := (Fintype.equivFin _ v).isLt
lemma stamp_pos (v : Vertex T d t) : 0 < stamp O v := by unfold stamp; omega

lemma stamp_inj : Function.Injective (stamp O (t := t)) := by
  intro v u eq
  have rem (x : Vertex T d t) : stamp O x % stride T d t = index x + 1 := by
    have h := index_lt x
    rw [stamp,Nat.mul_add_mod_self_right,Nat.mod_eq_of_lt (by unfold stride; omega)]
  have eq' := (rem v).symm.trans ((congrArg (· % stride T d t) eq).trans (rem u))
  apply (Fintype.equivFin _).injective
  exact Fin.ext (Nat.add_right_cancel eq')

private lemma phase_le (v : Vertex T d t) : phase v ≤ 2 := by
  rcases v with ⟨(u|i),j,x⟩|q|m <;> simp [phase]

lemma hour_stamp (v : Vertex T d t) : hour T d t (stamp O v) = when O v := by
  have h := index_lt v
  have hi := Nat.mul_le_mul_right (stride T d t) (phase_le v)
  have pos : 0 < 3*stride T d t := by unfold stride; omega
  have lower : when O v * (3*stride T d t) ≤ stamp O v := by unfold stamp; nlinarith
  have upper : stamp O v < (when O v + 1) * (3*stride T d t) := by
    unfold stamp; unfold stride at *; nlinarith
  exact Nat.le_antisymm (Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul pos).mpr upper))
    ((Nat.le_div_iff_mul_le pos).mpr lower)

lemma hour_mono {a b : ℕ} (h : a ≤ b) : hour T d t a ≤ hour T d t b := Nat.div_le_div_right h

lemma hour_step (c : ℕ) : hour T d t (c+1) ≤ hour T d t c + 1 := by
  let n := 3*stride T d t
  have pos : 0<n := by dsimp [n,stride]; omega
  have h : c < (c/n+1)*n := (Nat.div_lt_iff_lt_mul pos).mp (Nat.lt_succ_self _)
  apply Nat.le_of_lt_succ
  apply (Nat.div_lt_iff_lt_mul pos).mpr
  change c+1 < (c/n+1+1)*n
  rw [Nat.succ_mul]; omega

lemma ready {v : Vertex T d t} {c : ℕ} (h : stamp O v ≤ c) : when O v ≤ hour T d t c :=
  (hour_stamp O v).symm.le.trans (hour_mono h)

lemma later {v : Vertex T d t} {c : ℕ} (h : c < stamp O v) : hour T d t c ≤ when O v :=
  (hour_mono h.le).trans (hour_stamp O v).le

private lemma stamp_lt {u v : Vertex T d t} (h : 3*when O u+phase u < 3*when O v+phase v) :
    stamp O u < stamp O v := by
  have p := index_lt u
  have b := Nat.mul_le_mul_right (stride T d t) h
  rw [Nat.succ_mul] at b
  unfold stamp; unfold stride at *; omega

lemma arc_order {u v : Node T d} (h : nodeArc u v) (i j : Fin t) (x y : Bits t) :
    stamp O (fiber u i x) < stamp O (fiber v j y) := by
  apply stamp_lt
  rcases u with u|u <;> rcases v with v|v
  · have := O.respects _ _ h
    change 3*O.time u+1 < 3*O.time v+1; omega
  · obtain rfl : u = _ := h
    change 3*O.finish v+1 < 3*O.finish v+2; omega
  · exact False.elim h
  · exact False.elim h

lemma marker_order {i : Interval T d} {u : Node T d} (hu : Attached u i)
    (k : Group t) (b : Bits t) (j : Fin t) (x : Bits t) :
    stamp O (mark i k b) < stamp O (fiber u j x) := by
  apply stamp_lt
  cases u with
  | inl v =>
    obtain rfl : v = _ := hu
    change 3*O.onset i+0 < 3*O.onset i+1; omega
  | inr a =>
    obtain rfl : a=i := hu; have hi := O.duration a
    change O.onset a < O.finish a at hi
    change 3*O.onset a+0 < 3*O.finish a+2; omega

noncomputable def row (z : ℕ) (u : Node T d) : Finset (Node T d) := by
  classical exact Finset.univ.filter fun v => nodeArc u v ∧ z ≤ nodeHour O v

lemma mem_row {z : ℕ} {u v : Node T d} : v ∈ row O z u ↔ nodeArc u v ∧ z ≤ nodeHour O v := by
  classical simp [row]

noncomputable def pin (z : ℕ) (u : Node T d) : Option (Interval T d) :=
  (owner u).filter fun i => decide (z ≤ O.finish i)

lemma pin_some {z : ℕ} {u : Node T d} {i : Interval T d} : pin O z u = some i ↔ Attached u i ∧ z ≤ O.finish i := by
  simp [pin,Option.filter_eq_some_iff,owner_some O]

inductive Label (T : Template) (d t : ℕ) where
  | fixed (q : Coord d × Fin t)
  | fresh (v : Vertex T d t)
  | ordinary (j : Fin t) (out : Finset (Node T d)) (pin : Option (Interval T d))
  | group (g : Option (Interval T d × Group t))

noncomputable def groupTag (z : ℕ) (i : Interval T d) (k : Group t) : Option (Interval T d × Group t) :=
  if z ≤ O.finish i then some (i,k) else none

noncomputable def key (c : ℕ) : Vertex T d t → Label T d t
  | .inr (.inl q) => .fixed q
  | .inl (u,j,x) => if stamp O (fiber u j x) ≤ c then
      .ordinary j (row O (hour T d t c) u) (pin O (hour T d t c) u) else .fresh (fiber u j x)
  | .inr (.inr (i,k,x)) => if stamp O (mark i k x) ≤ c then
      .group (groupTag O (hour T d t c) i k) else .fresh (mark i k x)

noncomputable def advance (c : ℕ) : Label T d t → Label T d t := by
  classical exact fun
    | .fixed q => .fixed q
    | .fresh v => key O c v
    | .ordinary j out tag => .ordinary j (out.filter (fun v => hour T d t c ≤ nodeHour O v))
        (tag.filter (fun i => decide (hour T d t c ≤ O.finish i)))
    | .group tag => .group (tag.filter (fun p => decide (hour T d t c ≤ O.finish p.1)))

theorem advance_key {a c : ℕ} (ac : a ≤ c) (v : Vertex T d t) :
    advance O c (key O a v) = key O c v := by
  classical
  have zz : hour T d t a ≤ hour T d t c := hour_mono ac
  rcases v with ⟨u,j,x⟩|q|⟨i,k,x⟩
  · by_cases h : stamp O (fiber u j x) ≤ a
    · simp only [key,h,h.trans ac,if_true,advance,Label.ordinary.injEq,true_and]
      constructor
      · ext b; simp only [Finset.mem_filter,mem_row]; exact ⟨fun ⟨⟨e,_⟩,r⟩ => ⟨e,r⟩,fun ⟨e,r⟩ => ⟨⟨e,zz.trans r⟩,r⟩⟩
      · unfold pin
        cases ho : owner u with
        | none => rfl
        | some i =>
          by_cases f : hour T d t c ≤ O.finish i
          · simp [Option.filter,f,zz.trans f]
          · by_cases a' : hour T d t a ≤ O.finish i <;> simp [Option.filter,f,a'] <;> omega
    · simp only [key,h,if_false,advance]
  · rfl
  · by_cases h : stamp O (mark i k x) ≤ a
    · simp only [key,h,h.trans ac,if_true,advance,Label.group.injEq,groupTag]
      by_cases f : hour T d t c ≤ O.finish i
      · simp [Option.filter,f,zz.trans f]
      · by_cases a' : hour T d t a ≤ O.finish i <;> simp [Option.filter,f,a'] <;> omega
    · simp only [key,h,if_false,advance]

theorem refines {a c : ℕ} (ac : a ≤ c) : Refines (key O a (t := t)) (key O c) := by
  intro v u h; rw [← advance_key O ac v,← advance_key O ac u,h]

end Lax833301Proofs.SweepOrder
