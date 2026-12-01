import Lax833301Proofs.Compression
import Lax833301Proofs.TrackStructure

namespace Lax833301Proofs.FiberObservation

open Lax833301 Lax833301.Schedules Lax833301.Expansion Lax833301.Realization
open Lax833301.RedCounting Lax833301.Tracks Lax833301.ThreePartition Lax833301.Instances
open Lax833301.GraphOutput Lax228581.TwinWidth Lax228581Proofs.Main

private def parent (T : Template) (d : ℕ) : Event T (d+1) → T.Event
  | .inl v => .inl v
  | .inr (p,_) => .inr p

@[simp] private theorem parent_port (T : Template) (d : ℕ) (u : T.Event) (b : Bool) :
    parent T d (port T d u b) = u := by cases u <;> rfl

private theorem expanded_asymm (T : Template) (asymm : ∀ {u v}, T.arc u v → ¬ T.arc v u) (d : ℕ) :
    ∀ {u v}, arc T d u v → ¬ arc T d v u := by
  induction d with
  | zero => rintro u v ⟨rfl,rfl⟩ h; exact Bool.noConfusion h.1
  | succ d ih =>
    intro u v fwd back
    rcases fwd with ⟨a,b,hab,rfl,rfl⟩ | ⟨p,x,y,hxy,rfl,rfl⟩
    · rcases back with ⟨c,e,hce,hbc,hae⟩ | ⟨p,x,y,_,hbx,hay⟩
      · have h₁ := congrArg (parent T d) hbc; have h₂ := congrArg (parent T d) hae
        simp only [parent_port] at h₁ h₂; subst c; subst e; exact asymm hab hce
      · have h₁ := congrArg (parent T d) hbx; have h₂ := congrArg (parent T d) hay
        rw [parent_port] at h₁ h₂; change b = .inr p at h₁; change a = .inr p at h₂; rw [h₁,h₂] at hab; exact asymm hab hab
    · rcases back with ⟨c,e,hce,hyc,hxe⟩ | ⟨p',x',y',hyx,hy',hx'⟩
      · have h₁ := congrArg (parent T d) hyc; have h₂ := congrArg (parent T d) hxe
        rw [parent_port] at h₁ h₂; change .inr p = c at h₁; change .inr p = e at h₂; rw [← h₁,← h₂] at hce; exact asymm hce hce
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Sum.inr.inj hy'); obtain ⟨_,rfl⟩ := Prod.mk.inj (Sum.inr.inj hx')
        exact ih hxy hyx

private theorem incident (T : Template) (side : Bool)
    (base : ∀ v : T.Event, v ≠ .inl (if side then T.exit else T.entry) →
      ∃ u, if side then T.arc v u else T.arc u v) (d : ℕ) (v : Event T d)
    (hne : v ≠ terminal T d side) : ∃ u, if side then arc T d v u else arc T d u v := by
  induction d with
  | zero =>
    change Bool at v
    change v ≠ side at hne
    cases side <;> cases v
    · exact False.elim (hne rfl)
    · exact ⟨false,rfl,rfl⟩
    · exact ⟨true,rfl,rfl⟩
    · exact False.elim (hne rfl)
  | succ d ih =>
    change T.Fixed ⊕ (T.Probe × Event T d) at v
    rcases v with v | ⟨p,x⟩
    · obtain ⟨u,hu⟩ := base (.inl v) (fun e => hne (congrArg Sum.inl (Sum.inl.inj e)))
      refine ⟨port T d u (!side),?_⟩
      cases side <;> simp only [Bool.false_eq_true,if_false,if_true,Bool.not_true,Bool.not_false] at *
      · exact .inl ⟨_,_,hu,rfl,rfl⟩
      · exact .inl ⟨_,_,hu,rfl,rfl⟩
    · by_cases hx : x = terminal T d side
      · obtain ⟨u,hu⟩ := base (.inr p) (by simp)
        refine ⟨port T d u (!side),?_⟩; subst x
        cases side <;> simp only [Bool.false_eq_true,if_false,if_true,Bool.not_true,Bool.not_false] at *
        · exact .inl ⟨_,_,hu,rfl,rfl⟩
        · exact .inl ⟨_,_,hu,rfl,rfl⟩
      · obtain ⟨y,hy⟩ := ih x hx; refine ⟨Sum.inr (p,y),?_⟩
        cases side <;> simp only [Bool.false_eq_true,if_false,if_true] at *
        · exact .inr ⟨_,_,_,hy,rfl,rfl⟩
        · exact .inr ⟨_,_,_,hy,rfl,rfl⟩

private theorem legal_clock (I : Instance) (d : ℕ) (f : Clock (template I) d)
    (inc : ∀ u v, arc (template I) d u v → f u < f v) : Legal (template I) d f := by
  classical
  let T := template I
  induction d with
  | zero => exact inc false true ⟨rfl,rfl⟩
  | succ d ih =>
    refine ⟨fun p => ih (child f p) (fun x y h => inc _ _ (.inr ⟨p,x,y,h,rfl,rfl⟩)),
      fun u v h => inc _ _ (.inl ⟨u,v,h,rfl,rfl⟩),?_⟩
    letI : Nonempty (Event T (d+1)) := ⟨terminal T (d+1) false⟩
    obtain ⟨lo,_,hlo⟩ := Finset.exists_min_image Finset.univ f Finset.univ_nonempty
    obtain ⟨hi,_,hhi⟩ := Finset.exists_max_image Finset.univ f Finset.univ_nonempty
    have a : lo = terminal T (d+1) false := by
      by_contra he
      obtain ⟨v,hv⟩ := incident T false (TrackStructure.has_pred I) _ lo he
      exact (hlo v (Finset.mem_univ _)).not_gt (inc _ _ hv)
    have b : hi = terminal T (d+1) true := by
      by_contra he
      obtain ⟨v,hv⟩ := incident T true (TrackStructure.has_succ I) _ hi he
      exact (hhi v (Finset.mem_univ _)).not_gt (inc _ _ hv)
    subst lo; subst hi; exact fun x => ⟨hlo x (Finset.mem_univ _),hhi x (Finset.mem_univ _)⟩

/--
---
conclusion: Lax833301.FiberObservation.observe
---
Take the first compression time of each event in a width-bounded partition
sequence. Every arc increases this time. The two terminals are extremal in
each replacement, and the parts containing the active markers witness the
red-neighbor observations at each cut.
-/
theorem observe (I : Instance) (d t w : ℕ) (J : Input) (hJ : Represents I d t J)
    (ht : 0 < t) (codes : t^2 < 2^t) (start : w+3 < 2^t) (low : twinWidth J.graph ≤ w) :
    ∃ f : Clock (template I) d, Legal (template I) d f ∧
      ∀ z q, Nonempty (Observation (load (template I) d f z q) t w) := by
  classical
  obtain ⟨e⟩ := hJ
  obtain ⟨trivialSeq⟩ := Lax228581Proofs.TwinWidth.SimpleGraph.hasTwinWidthAtMost_card J.graph
  have existsWidth : {k | HasTwinWidthAtMost J.graph k}.Nonempty := ⟨_,⟨submittedOfSource trivialSeq⟩⟩
  obtain ⟨S⟩ := hasTwinWidthAtMost_mono (Nat.sInf_mem existsWidth) low
  let seq := mapIsoPartitionSequence e S
  refine ⟨fun v => Compression.time seq ht (.inl v),legal_clock I d _ ?_,Compression.observation seq ht codes start⟩
  intro u v h
  exact Compression.arc_time seq ht start (u := .inl u) (v := .inl v) h
    (expanded_asymm (template I) (TrackStructure.asymm I) d h)

end Lax833301Proofs.FiberObservation
