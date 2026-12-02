import Lax833301.PathBags
import Lax833301Proofs.Frontier

namespace Lax833301Proofs.SkeletonLayout

open Lax833301 Lax833301.ThreePartition Lax833301.Tracks Lax833301.Schedules
open Lax833301Proofs.TrackStructure

/-- An interval of bag indices. -/
structure Span where
  lo : ℕ
  hi : ℕ
  deriving DecidableEq

def Span.At (s : Span) (z : ℕ) := s.lo ≤ z ∧ z ≤ s.hi

def Span.Meets (s t : Span) := s.lo ≤ t.hi ∧ t.lo ≤ s.hi

def itemsStride (I : Instance) := nameLength I + 2*I.b + 4
def binStride (I : Instance) := 3*nameLength I + 2*I.b + 4

/-- At bin boundaries the name and size tracks have the same index. -/
def trackIndex (stride len i : ℕ) := (i/len)*stride + i%len
abbrev nt (I : Instance) := trackIndex (binStride I) (3*nameLength I)
abbrev st (I : Instance) := trackIndex (binStride I) (2*I.b)

private lemma track_strict {s n : ℕ} (hn : 0 < n) (hs : n ≤ s) : StrictMono (trackIndex s n) := by
  intro a b hab
  rcases Nat.eq_or_lt_of_le (Nat.div_le_div_right (c := n) hab.le) with eq | lt
  · have a' := Nat.div_add_mod a n; have b' := Nat.div_add_mod b n; rw [eq] at a'; dsimp [trackIndex]; rw [eq]; omega
  · have le := Nat.mul_le_mul_right s lt; rw [Nat.succ_mul] at le
    have := Nat.mod_lt a hn; dsimp [trackIndex]; omega

lemma nt_strict (I : Instance) : StrictMono (nt I) :=
  track_strict (Nat.mul_pos (by decide) (name_pos I)) (by dsimp [binStride]; omega)
lemma st_strict (I : Instance) : StrictMono (st I) :=
  track_strict (Nat.mul_pos (by decide) (capacity_pos I)) (by dsimp [binStride]; omega)

private lemma track_bin (s j n : ℕ) (h : 0 < n) : trackIndex s n (j*n) = j*s := by
  simp [trackIndex,Nat.mul_div_cancel _ h]

lemma common (I : Instance) (j : ℕ) : nt I (3*j*nameLength I) = st I (2*j*I.b) := by
  rw [show 3*j*nameLength I=j*(3*nameLength I) by ring,show 2*j*I.b=j*(2*I.b) by ring]
  exact (track_bin _ _ _ (Nat.mul_pos (by decide) (name_pos I))).trans (track_bin _ _ _ (Nat.mul_pos (by decide) (capacity_pos I))).symm

lemma common_boundary {I : Instance} {j k : ℕ} (h : binBoundary I j k) : nt I (j*nameLength I) = st I k := by
  obtain ⟨_,_,d,rfl⟩ := h
  have eq : 3*(j/3) = j := by omega
  simpa only [eq] using common I (j/3)

def lastBag (I : Instance) := max (items I*itemsStride I) (max (nt I (stages I+2)) (st I (slots I+2)))

def span (I : Instance) : Label → Span
  | .entry | .exit | .gate | .collector => ⟨0,lastBag I⟩
  | .item i _ => ⟨i*itemsStride I,(i+1)*itemsStride I-1⟩
  | .bit i k => ⟨i*itemsStride I+k,i*itemsStride I+k+1⟩
  | .letter i v => ⟨i*itemsStride I+nameLength I+v,i*itemsStride I+nameLength I+v+1⟩
  | .stage u _ => ⟨nt I u,nt I (u+1)⟩
  | .name u _ _ => ⟨nt I (u-1),nt I (u+1)⟩
  | .slot v _ => ⟨st I (v-1),st I (v+2)⟩
  | .boundary j => ⟨nt I (j*nameLength I),nt I (j*nameLength I)⟩

private lemma size_small {I : Instance} {i : ℕ} (hi : i < items I) : 2*itemSize I i < I.b := by
  simpa only [itemSize,dif_pos hi] using I.small ⟨i,hi⟩

private lemma word_bounds {I : Instance} {i k : ℕ} (hi : i < items I) (hk : k < 2*itemSize I i) :
    nameLength I+k+1 < itemsStride I := by have := size_small hi; dsimp [itemsStride]; omega

lemma ordered_span {I : Instance} (a : Label) (h : Valid I a) : (span I a).lo ≤ (span I a).hi ∧ (span I a).hi ≤ lastBag I := by
  have item := Nat.le_max_left (items I*itemsStride I) (max (nt I (stages I+2)) (st I (slots I+2)))
  have name := (Nat.le_max_left (nt I (stages I+2)) (st I (slots I+2))).trans (Nat.le_max_right (items I*itemsStride I) _)
  have size := (Nat.le_max_right (nt I (stages I+2)) (st I (slots I+2))).trans (Nat.le_max_right (items I*itemsStride I) _)
  change _ ≤ lastBag I at item name size
  cases a <;> simp only [span,Valid] at h ⊢
  all_goals try exact ⟨Nat.zero_le _,le_rfl⟩
  case stage => exact ⟨(nt_strict I).monotone (by omega), ((nt_strict I).monotone (by omega)).trans name⟩
  case name => exact ⟨(nt_strict I).monotone (by omega), ((nt_strict I).monotone (by omega)).trans name⟩
  case slot => exact ⟨(st_strict I).monotone (by omega), ((st_strict I).monotone (by omega)).trans size⟩
  case boundary => exact ⟨le_rfl, ((nt_strict I).monotone ((Nat.mul_le_mul_right _ h).trans (Nat.le_add_right _ 2))).trans name⟩
  case item i _ =>
    have h' := Nat.mul_le_mul_right (itemsStride I) h; rw [Nat.succ_mul] at h'
    have hi : 0 < itemsStride I := by dsimp [itemsStride]; omega
    rw [Nat.add_mul,one_mul]; omega
  case bit i k =>
    have le := Nat.mul_le_mul_right (itemsStride I) h.1; rw [Nat.succ_mul] at le
    have room : k+1 < itemsStride I := by dsimp [itemsStride]; omega
    omega
  case letter i k =>
    have le := Nat.mul_le_mul_right (itemsStride I) h.1; rw [Nat.succ_mul] at le
    have := word_bounds h.1 h.2; omega

lemma arc_meets {I : Instance} {a b : Label} (ha : Valid I a) (hb : Valid I b) (h : precedes I a b) :
    (span I a).Meets (span I b) := by
  have la := ordered_span a ha; have lb := ordered_span b hb
  cases a <;> cases b <;> (repeat' cases_type Bool) <;> simp only [precedes] at h <;> try contradiction
  all_goals simp only [span,Span.Meets,Valid] at *
  all_goals try omega
  all_goals try (obtain ⟨rfl,rfl⟩ := h)
  all_goals try subst_vars
  all_goals first
    | constructor <;> apply (nt_strict I).monotone <;> omega
    | constructor <;> apply (st_strict I).monotone <;> omega
    | skip
  all_goals try simp only [Bool.false_eq_true,if_true,if_false,stages] at *
  all_goals first
    | constructor <;> apply (nt_strict I).monotone <;> omega
    | constructor <;> omega
    | skip
  case slot.boundary.false.inl => simp [nt,st,trackIndex]
  case slot.boundary.false.inr => rename_i e; rw [common_boundary e]; constructor <;> apply (st_strict I).monotone <;> omega
  case boundary.slot.true =>
    rcases h with ⟨rfl,e⟩ | mid
    · rw [common]; constructor <;> apply (st_strict I).monotone <;> dsimp [slots] at e <;> omega
    · rw [common_boundary mid]; constructor <;> apply (st_strict I).monotone <;> omega
  case bit.letter => obtain ⟨rfl,_,rfl⟩ := h; omega
  case letter.item.true => obtain ⟨rfl,_⟩ := h; have := word_bounds ha.1 ha.2; rw [Nat.add_mul,one_mul]; omega

open Lax833301Proofs.Frontier (Bucket)

abbrev HostKey := Bucket × Fin 2
private def hostKey : Label → HostKey
  | .entry => (.neutral 0,0) | .exit => (.neutral 1,0) | .gate => (.neutral 2,0) | .collector => (.neutral 3,0)
  | .stage u c => (.stage ⟨u%3,by omega⟩ c,0)
  | .name u r c => (.name ⟨u%3,by omega⟩ ⟨r%4,by omega⟩ c,0)
  | .slot v c => (.slot (some ⟨v%4,by omega⟩) c,0)
  | .boundary _ => (.boundary (.inl false),0)
  | .item _ c => (.item c,0)
  | .bit _ k => (.bit,⟨k%2,by omega⟩)
  | .letter _ k => (.letter,⟨k%2,by omega⟩)

private lemma nearby {f : ℕ → ℕ} (inc : StrictMono f) {a b z u v : ℕ}
    (hu : f (u-a) ≤ z ∧ z ≤ f (u+b)) (hv : f (v-a) ≤ z ∧ z ≤ f (v+b)) : v ≤ u+(a+b) := by
  by_contra! far; exact ((hu.2.trans_lt (inc (show u+b < v-a by omega))).trans_le hv.1).false

private lemma one_item {n i j z : ℕ} (hi : i*n ≤ z ∧ z < (i+1)*n) (hj : j*n ≤ z ∧ z < (j+1)*n) : i = j := by
  rcases lt_trichotomy i j with h | h | h
  · exact False.elim ((hi.2.trans_le ((Nat.mul_le_mul_right n h).trans hj.1)).false)
  · exact h
  · exact False.elim ((hj.2.trans_le ((Nat.mul_le_mul_right n h).trans hi.1)).false)

private lemma host_inj {I : Instance} {a b : Label} {z : ℕ} (va : Valid I a) (vb : Valid I b)
    (ha : (span I a).At z) (hb : (span I b).At z) (eq : hostKey a = hostKey b) : a = b := by
  cases a <;> cases b <;> simp [hostKey] at eq ⊢
  all_goals simp only [span,Span.At,Valid] at va vb ha hb
  case stage.stage =>
    have x := nearby (nt_strict I) (a := 0) (b := 1) ha hb
    have y := nearby (nt_strict I) (a := 0) (b := 1) hb ha
    exact ⟨by omega,eq.2⟩
  case name.name =>
    have x := nearby (nt_strict I) (a := 1) (b := 1) ha hb
    have y := nearby (nt_strict I) (a := 1) (b := 1) hb ha
    exact ⟨by omega,by omega,eq.2.2⟩
  case slot.slot =>
    have x := nearby (st_strict I) (a := 1) (b := 2) ha hb
    have y := nearby (st_strict I) (a := 1) (b := 2) hb ha
    exact ⟨by omega,eq.2⟩
  case boundary.boundary =>
    apply Nat.eq_of_mul_eq_mul_right (name_pos I); apply (nt_strict I).injective; omega
  case item.item i c j e =>
    have pos : 0 < itemsStride I := by dsimp [itemsStride]; omega
    have head {i : ℕ} : 0 < (i+1)*itemsStride I := Nat.mul_pos (Nat.succ_pos _) pos
    exact ⟨one_item ⟨ha.1,by have := @head i; omega⟩ ⟨hb.1,by have := @head j; omega⟩,eq⟩
  case bit.bit i k j l =>
    have room {u : ℕ} (h : u < nameLength I) : u+1 < itemsStride I := by dsimp [itemsStride]; omega
    have ij : i = j := one_item (n := itemsStride I) (z := z) ⟨by omega,by rw [Nat.add_mul,one_mul]; have := room va.2; omega⟩
      ⟨by omega,by rw [Nat.add_mul,one_mul]; have := room vb.2; omega⟩
    subst j; exact ⟨rfl,by omega⟩
  case letter.letter i k j l =>
    have ij : i = j := one_item (n := itemsStride I) (z := z) ⟨by omega,by rw [Nat.add_mul,one_mul]; have := word_bounds va.1 va.2; omega⟩
      ⟨by omega,by rw [Nat.add_mul,one_mul]; have := word_bounds vb.1 vb.2; omega⟩
    subst j; exact ⟨rfl,by omega⟩

open scoped Classical in
lemma host_bound (I : Instance) (z : ℕ) :
    (Finset.univ.filter (fun e : (template I).Event => (span I (tag I e)).At z)).card ≤ Fintype.card HostKey := by
  classical
  rw [← Finset.card_univ]; apply Finset.card_le_card_of_injOn (hostKey ∘ tag I) (fun _ _ => Finset.mem_univ _)
  intro a ha b hb e
  apply tag_injective I (host_inj (tag_valid I a) (tag_valid I b) (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2 e)

end Lax833301Proofs.SkeletonLayout
