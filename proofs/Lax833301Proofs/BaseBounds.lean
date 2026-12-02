import Lax833301Proofs.TrackSizes

namespace Lax833301Proofs.BaseBounds

open Lax833301 Lax833301.ThreePartition Lax833301.Tracks Lax833301.Schedules
open Lax833301Proofs.TrackStructure Lax833301Proofs.TrackClocks Lax833301Proofs.TrackNames Lax833301Proofs.TrackSizes

open scoped Classical

variable {I : Instance} (S : Schedule I)

def live (z : ℕ) (b : Blocker I) := S.t (endpoint b false) ≤ z ∧ z < S.t (endpoint b true)

lemma lock_before {i j : Fin (items I)} (h : window S i < window S j) :
    S.t (.item i true) ≤ S.t (.item j false) :=
  (window_spec S i).2.trans ((boundary_mono S h (window S j).isLt.le).trans (window_spec S j).1)

lemma only_lock {i j : Fin (items I)} {z : ℕ} (a : live S z (.inl i)) (b : live S z (.inl j)) : i = j := by
  rcases lt_trichotomy (window S i) (window S j) with h | h | h
  · exact False.elim ((a.2.trans_le (lock_before S h)).not_ge b.1)
  · exact one_per_window S h
  · exact False.elim ((b.2.trans_le (lock_before S h)).not_ge a.1)

lemma names_separated {u v r : ℕ} (h : u+2 ≤ v) (hv : v ≤ stages I) (hr : r < 4) :
    S.t (.name u r true) < S.t (.name v r false) := by
  have a := S.lt (a := .name u r true) (b := .stage u true) ⟨by omega,hr⟩ (by change _ < _; omega) rfl
  have b := S.lt (a := .stage (v-1) false) (b := .name v r false) (by change _ < _; omega) ⟨hv,hr⟩ (by change _ = _+1; omega)
  exact a.trans ((before_stage S (by omega) (by omega)).trans b)

lemma slots_separated {u v : ℕ} (h : u+2 ≤ v) (hv : v < slots I) : S.t (.slot u true) < S.t (.slot v false) :=
  (S.lt (a := .slot u true) (b := .slot (u+2) false) (by change _ < _; omega) (by change _ < _; omega) rfl).trans_le
    (opens_mono S h hv)

private def liveCode : Blocker I → ℕ
  | .inl _ => 0
  | .inr (.inl (u,r)) => 1+2*r.val+u.val%2
  | .inr (.inr v) => 9+v.val%2

private theorem liveCode_lt (b : Blocker I) : liveCode b < 11 := by
  rcases b with i | (⟨u,r⟩ | v) <;> simp only [liveCode] <;> omega

private theorem name_inj {z : ℕ} {u v : Fin (stages I+1)} {r s : Fin 4}
    (a : live S z (.inr (.inl (u,r)))) (b : live S z (.inr (.inl (v,s))))
    (e : 1+2*r.val+u.val%2 = 1+2*s.val+v.val%2) : (u,r) = (v,s) := by
  have rs : r = s := Fin.ext (by omega); subst s
  have near {u v : Fin (stages I+1)} (a : live S z (.inr (.inl (u,r)))) (b : live S z (.inr (.inl (v,r)))) : u.val < v.val+2 := by
    by_contra! rev; exact (b.2.trans (names_separated S rev (Nat.le_of_lt_succ u.isLt) r.isLt)).not_ge a.1
  have := near a b; have := near b a
  exact Prod.ext (Fin.ext (show u.val = v.val by omega)) rfl

private theorem size_inj {z : ℕ} {u v : Fin (slots I)} (a : live S z (.inr (.inr u))) (b : live S z (.inr (.inr v)))
    (e : 9+u.val%2 = 9+v.val%2) : u = v := by
  have near {u v : Fin (slots I)} (a : live S z (.inr (.inr u))) (b : live S z (.inr (.inr v))) : u.val < v.val+2 := by
    by_contra! rev; exact (b.2.trans (slots_separated S rev u.isLt)).not_ge a.1
  have := near a b; have := near b a; exact Fin.ext (by omega)

lemma live_bound (z : ℕ) (p : Blocker I → Prop) (dec : DecidablePred p)
    (active : ∀ b, p b → live S z b) : (@Finset.filter _ p dec Finset.univ).card ≤ 11 := by
  classical
  letI := dec
  rw [← Finset.card_range 11]
  apply Finset.card_le_card_of_injOn liveCode
  · exact fun b _ => Finset.mem_range.mpr (liveCode_lt b)
  · intro a ha b hb e
    have x := active a (Finset.mem_filter.mp ha).2; have y := active b (Finset.mem_filter.mp hb).2
    rcases a with i | (⟨u,r⟩ | v) <;> rcases b with j | (⟨k,s⟩ | l)
    all_goals simp only [liveCode] at e
    all_goals first
      | exact congrArg Sum.inl (only_lock S x y)
      | exact congrArg (Sum.inr ∘ Sum.inl) (name_inj S x y e)
      | exact congrArg (Sum.inr ∘ Sum.inr) (size_inj S x y e)
      | exfalso; omega

end Lax833301Proofs.BaseBounds
