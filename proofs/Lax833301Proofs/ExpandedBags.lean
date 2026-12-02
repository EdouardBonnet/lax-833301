import Lax833301Proofs.SkeletonLayout
import Lax833301.SkeletonOutput

namespace Lax833301Proofs.ExpandedBags

open Lax833301 Lax833301.Schedules Lax833301.ThreePartition Lax833301.Tracks Lax833301.Expansion
open Lax833301.PathBags Lax183560.PathDecomposition Lax833301Proofs.TrackStructure Lax833301Proofs.SkeletonLayout

open scoped Classical

variable (I : Instance)

noncomputable abbrev T := template I
private def radix := 2+items I+nameLength I+2*I.b
def index : Probe I → ℕ
  | .inl j => 3*j.val
  | .inr (.inl (i,k)) => 3*(i.val*radix I+k.val)+1
  | .inr (.inr ⟨i,k⟩) => 3*(i.val*radix I+k.val)+2

def capacity := 3*((radix I+1)*radix I)+3

lemma index_lt (p : Probe I) : index I p < capacity I := by
  have hr : 0 < radix I := by dsimp [radix]; omega
  have numeric {i k : ℕ} (hi : i < items I) (hk : k < radix I) : i*radix I+k < (radix I+1)*radix I := by
    have le : i+1 ≤ radix I+1 := by dsimp [radix]; omega
    have h := Nat.mul_le_mul_right (radix I) le; rw [Nat.add_mul,one_mul] at h; omega
  rcases p with j | (⟨i,k⟩ | ⟨i,k⟩)
  · dsimp [index,capacity]; have le : radix I ≤ (radix I+1)*radix I := by rw [Nat.add_mul,one_mul]; omega
    have := j.isLt; dsimp [radix] at le ⊢; omega
  · have := numeric i.isLt (k := k.val) (by dsimp [radix]; have := k.isLt; omega); dsimp [index,capacity]; omega
  · have := numeric i.isLt (k := k.val) (by dsimp [radix]; have := k.isLt; have := I.small i; omega); dsimp [index,capacity]; omega

private lemma pair_unique {B i j k l : ℕ} (hk : k < B) (hl : l < B) (e : i*B+k = j*B+l) : i = j ∧ k = l := by
  have m := congrArg (·%B) e; simp only [Nat.mul_comm _ B,Nat.mul_add_mod,Nat.mod_eq_of_lt hk,Nat.mod_eq_of_lt hl] at m
  rw [m,Nat.add_right_cancel_iff] at e
  exact ⟨Nat.eq_of_mul_eq_mul_right (by omega) e,m⟩

lemma index_inj : Function.Injective (index I) := by
  intro p q e
  rcases p with j | (⟨i,k⟩ | ⟨i,k⟩) <;> rcases q with l | (⟨a,b⟩ | ⟨a,b⟩) <;> dsimp [index] at e <;> try (exfalso; omega)
  · exact congrArg Sum.inl (Fin.ext (by omega))
  · have eq := pair_unique (B := radix I) (i := i.val) (j := a.val) (k := k.val) (l := b.val)
      (by dsimp [radix]; have := k.isLt; omega) (by dsimp [radix]; have := b.isLt; omega) (by omega)
    exact congrArg (Sum.inr ∘ Sum.inl) (Prod.ext (Fin.ext eq.1) (Fin.ext eq.2))
  · have eq := pair_unique (B := radix I) (i := i.val) (j := a.val) (k := k.val) (l := b.val)
      (by dsimp [radix]; have := k.isLt; have := I.small i; omega) (by dsimp [radix]; have := b.isLt; have := I.small a; omega) (by omega)
    have hi := Fin.ext eq.1; subst a
    have hk : k = b := Fin.ext eq.2; subst b; rfl

def length : ℕ → ℕ
  | 0 => 1
  | d+1 => (lastBag I+1)*(capacity I*length d)

def block (d : ℕ) := capacity I * length I d

def widen (s : Span) (n : ℕ) : Span := ⟨s.lo*n,(s.hi+1)*n-1⟩
def shift (a : ℕ) (s : Span) : Span := ⟨a+s.lo,a+s.hi⟩
def host (e : (T I).Event) := span I (tag I e)
def group (p : Probe I) := (host I (.inr p)).lo*capacity I + index I p
def offset (d : ℕ) (p : Probe I) := group I p*length I d

def IsTerminal (d : ℕ) (e : Event (T I) d) := e = terminal (T I) d false ∨ e = terminal (T I) d true

noncomputable def interval : (d : ℕ) → Event (T I) d → Span
  | 0, _ => ⟨0,0⟩
  | d+1, .inl v => widen (host I (.inl v)) (block I d)
  | d+1, .inr (p,e) => if IsTerminal I d e then widen (host I (.inr p)) (block I d)
    else shift (offset I d p) (interval d e)

private lemma cap_pos : 0 < capacity I := by dsimp [capacity]; omega
lemma length_pos (d : ℕ) : 0 < length I d := by induction d with | zero => exact Nat.zero_lt_one | succ d ih => exact Nat.mul_pos (Nat.succ_pos _) (Nat.mul_pos (cap_pos I) ih)
lemma block_pos (d : ℕ) : 0 < block I d := Nat.mul_pos (cap_pos I) (length_pos I d)
private lemma group_inj : Function.Injective (group I) := by
  intro p q h; exact index_inj I (pair_unique (index_lt I p) (index_lt I q) h).2

private lemma offset_lo (d : ℕ) (p : Probe I) : (host I (.inr p)).lo*block I d ≤ offset I d p := by
  dsimp [block,offset,group]; rw [Nat.add_mul,Nat.mul_assoc]; omega
private lemma offset_hi (d : ℕ) (p : Probe I) : offset I d p + length I d ≤ ((host I (.inr p)).lo+1)*block I d := by
  have h : group I p+1 ≤ ((host I (.inr p)).lo+1)*capacity I := by dsimp [group]; rw [Nat.add_mul,one_mul]; have := index_lt I p; omega
  have bound := Nat.mul_le_mul_right (length I d) h; simpa only [Nat.add_mul,one_mul,Nat.mul_assoc,offset,block] using bound

private lemma host_bounds (e : (T I).Event) : (host I e).lo ≤ (host I e).hi ∧ (host I e).hi ≤ lastBag I := ordered_span _ (tag_valid I e)

private lemma wide_bounds {s : Span} {d : ℕ} (h : s.lo ≤ s.hi ∧ s.hi ≤ lastBag I) :
    (widen s (block I d)).lo ≤ (widen s (block I d)).hi ∧ (widen s (block I d)).hi < length I (d+1) := by
  have pos := block_pos I d
  have a := Nat.mul_lt_mul_of_pos_right (show s.lo < s.hi+1 by omega) pos
  have b := Nat.mul_le_mul_right (block I d) (Nat.succ_le_succ h.2)
  change (s.hi+1)*block I d ≤ (lastBag I+1)*block I d at b
  change s.lo*block I d ≤ (s.hi+1)*block I d-1 ∧ (s.hi+1)*block I d-1 < (lastBag I+1)*block I d; omega

lemma bounds (d : ℕ) (e : Event (T I) d) : (interval I d e).lo ≤ (interval I d e).hi ∧ (interval I d e).hi < length I d := by
  induction d with
  | zero => exact ⟨le_rfl,Nat.zero_lt_one⟩
  | succ d ih =>
    change (T I).Fixed ⊕ ((T I).Probe × Event (T I) d) at e; rcases e with v | ⟨p,e⟩
    · exact wide_bounds I (host_bounds I (.inl v))
    · rw [interval]; split
      · exact wide_bounds I (host_bounds I (.inr p))
      · have child := ih e; have top := offset_hi I d p
        have hb := host_bounds I (.inr p)
        have max := Nat.mul_le_mul_right (block I d) (Nat.succ_le_succ (hb.1.trans hb.2))
        change ((host I (.inr p)).lo+1)*block I d ≤ (lastBag I+1)*block I d at max
        change _+_ ≤ _+_ ∧ offset I d p+_ < (lastBag I+1)*block I d; omega

private lemma at_wide {s : Span} {z n : ℕ} (hn : 0 < n) : (widen s n).At z ↔ s.At (z/n) := by
  change (s.lo*n ≤ z ∧ z ≤ (s.hi+1)*n-1) ↔ (s.lo ≤ z/n ∧ z/n ≤ s.hi)
  have pos := Nat.mul_pos (Nat.succ_pos s.hi) hn
  have a := Nat.le_div_iff_mul_le hn (x := s.lo) (y := z)
  have b := Nat.div_lt_iff_lt_mul (y := s.hi+1) (x := z) hn
  change 0 < (s.hi+1)*n at pos
  omega

private lemma embed (d : ℕ) (p : Probe I) (e : Event (T I) d) {z : ℕ} (h : (interval I d e).At z) :
    (interval I (d+1) (.inr (p,e))).At (offset I d p+z) := by
  change (if IsTerminal I d e then widen (host I (.inr p)) (block I d) else shift (offset I d p) (interval I d e)).At _
  split
  · have le := offset_lo I d p; have cap := offset_hi I d p
    have bz := bounds I d e; have hb := (host_bounds I (.inr p)).1
    have m := Nat.mul_le_mul_right (block I d) (Nat.succ_le_succ hb)
    change ((host I (.inr p)).lo+1)*block I d ≤ ((host I (.inr p)).hi+1)*block I d at m
    dsimp only [widen,Span.At]; obtain ⟨a,b⟩ := h; omega
  · exact ⟨Nat.add_le_add_left h.1 _,Nat.add_le_add_left h.2 _⟩

private lemma port_span (d : ℕ) (u : (T I).Event) (last : Bool) :
    interval I (d+1) (port (T I) d u last) = widen (host I u) (block I d) := by
  cases u with
  | inl u => rfl
  | inr p => cases last <;> simp [port,interval,IsTerminal]

private lemma wide_share (d : ℕ) (u v : (T I).Event) (a b : Bool) (h : (host I u).Meets (host I v)) :
    ∃ z, (interval I (d+1) (port (T I) d u a)).At z ∧ (interval I (d+1) (port (T I) d v b)).At z := by
  let k := max (host I u).lo (host I v).lo
  use k * block I d; rw [port_span,port_span,at_wide (block_pos I d),at_wide (block_pos I d),Nat.mul_div_cancel _ (block_pos I d)]
  exact ⟨⟨le_max_left _ _,max_le (host_bounds I u).1 h.2⟩,⟨le_max_right _ _,max_le h.1 (host_bounds I v).1⟩⟩

lemma arc_cover (d : ℕ) {u v : Event (T I) d} (edge : arc (T I) d u v) :
    ∃ z, (interval I d u).At z ∧ (interval I d v).At z := by
  induction d with
  | zero => exact ⟨0,⟨le_rfl,le_rfl⟩,⟨le_rfl,le_rfl⟩⟩
  | succ d ih =>
    rcases edge with ⟨a,b,h,rfl,rfl⟩ | ⟨p,x,y,h,rfl,rfl⟩
    · exact wide_share I d _ _ _ _ (arc_meets (tag_valid I a) (tag_valid I b) h)
    · obtain ⟨z,a,b⟩ := ih h; exact ⟨_,embed I d p _ a,embed I d p _ b⟩

lemma ends_cover (d : ℕ) (i : Interval (T I) d) : ∃ z, (interval I d (endpoint (T I) d i false)).At z ∧
    (interval I d (endpoint (T I) d i true)).At z := by
  induction d with
  | zero => exact ⟨0,⟨le_rfl,le_rfl⟩,⟨le_rfl,le_rfl⟩⟩
  | succ d ih =>
    change Blocker I ⊕ (Probe I × Interval (T I) d) at i; rcases i with i | ⟨p,j⟩
    · apply wide_share I d (.inl ((T I).opening i)) (.inl ((T I).closing i)) false true
      apply arc_meets (tag_valid I _) (tag_valid I _)
      rcases i with i | (⟨u,r⟩ | v)
      · exact rfl
      · exact .inl ⟨rfl,rfl⟩
      · exact .inl rfl
    · obtain ⟨z,a,b⟩ := ih j; exact ⟨_,embed I d p _ a,embed I d p _ b⟩

noncomputable def here (d z : ℕ) : Finset (Event (T I) d) := Finset.univ.filter fun e => (interval I d e).At z

@[simp] lemma mem_here {d z : ℕ} {e : Event (T I) d} : e ∈ here I d z ↔ (interval I d e).At z := by simp [here]

private theorem shift_spec {d z : ℕ} {p : Probe I} {e : Event (T I) d}
    (h : (shift (offset I d p) (interval I d e)).At z) :
    z/length I d = group I p ∧ (interval I d e).At (z%length I d) := by
  obtain ⟨a,b⟩ := h
  change group I p*length I d+(interval I d e).lo ≤ z at a
  change z ≤ group I p*length I d+(interval I d e).hi at b
  have len := (bounds I d e).2
  have up : z < (group I p+1)*length I d := by rw [Nat.add_mul,one_mul]; omega
  have positive := length_pos I d
  have hi := (Nat.div_lt_iff_lt_mul positive).mpr up
  have lo := (Nat.le_div_iff_mul_le positive).mpr (show group I p*length I d ≤ z by omega)
  have eq : z/length I d = group I p := by omega
  have rem := Nat.div_add_mod z (length I d); rw [eq,Nat.mul_comm] at rem
  exact ⟨eq,by unfold Span.At; omega⟩

private noncomputable def label (d : ℕ) : Event (T I) (d+1) → ((T I).Event × Bool) ⊕ Event (T I) d
  | .inl v => .inl (.inl v,false)
  | .inr (p,e) => if e = terminal (T I) d false then .inl (.inr p,false)
    else if e = terminal (T I) d true then .inl (.inr p,true) else .inr e

private theorem label_inj {d z : ℕ} {a b : Event (T I) (d+1)} (ha : a ∈ here I (d+1) z) (hb : b ∈ here I (d+1) z)
    (eq : label I d a = label I d b) : a = b := by
  change (T I).Fixed ⊕ ((T I).Probe × Event (T I) d) at a b
  rcases a with a | ⟨p,x⟩ <;> rcases b with b | ⟨q,y⟩
  · exact congrArg Sum.inl (by simpa [label] using eq : a = b)
  · simp only [label] at eq; split_ifs at eq <;> simp at eq
  · simp only [label] at eq; split_ifs at eq <;> simp at eq
  · have internal (tx : ¬ IsTerminal I d x) (ty : ¬ IsTerminal I d y) (xy : x = y) :
        (Sum.inr (p,x) : Event (T I) (d+1)) = Sum.inr (q,y) := by
      have x₁ := (mem_here I).mp ha; have x₂ := (mem_here I).mp hb
      change (if IsTerminal I d x then widen (host I (.inr p)) (block I d) else shift (offset I d p) (interval I d x)).At z at x₁
      change (if IsTerminal I d y then widen (host I (.inr q)) (block I d) else shift (offset I d q) (interval I d y)).At z at x₂
      rw [if_neg tx] at x₁; rw [if_neg ty] at x₂
      have pq := group_inj I ((shift_spec I x₁).1.symm.trans (shift_spec I x₂).1)
      rw [pq,xy]
    simp only [label] at eq
    split_ifs at eq <;> simp at eq <;> first | exact internal (by unfold IsTerminal; tauto) (by unfold IsTerminal; tauto) eq | grind

def width (d : ℕ) := 2 + d*(2*Fintype.card HostKey)

lemma width_bound (d z : ℕ) : (here I d z).card ≤ width d := by
  induction d generalizing z with
  | zero =>
    have b : Fintype.card (Event (T I) 0) = 2 := by change Fintype.card Bool = 2; decide
    exact (Finset.card_le_univ _).trans (by rw [b]; simp [width])
  | succ d ih =>
    let H : Finset (T I).Event := Finset.univ.filter fun v => (host I v).At (z/block I d)
    let C := here I d (z%length I d)
    have map : Set.MapsTo (label I d) (here I (d+1) z) (((H ×ˢ (Finset.univ : Finset Bool)).disjSum C) : Finset _) := by
      intro a ha; have mem := (mem_here I).mp ha
      change (T I).Fixed ⊕ ((T I).Probe × Event (T I) d) at a
      rcases a with v | ⟨p,x⟩
      · have h := (at_wide (block_pos I d)).mp (show (widen (host I (.inl v)) (block I d)).At z from mem)
        simpa [label,H] using h
      · change (if IsTerminal I d x then _ else shift (offset I d p) (interval I d x)).At z at mem
        by_cases t : IsTerminal I d x
        · rw [if_pos t] at mem; have h := (at_wide (block_pos I d)).mp mem
          rcases t with rfl | rfl <;> simp [label,H,h] <;> split <;> simp [H,h]
        · rw [if_neg t] at mem; have h := (shift_spec I mem).2
          simp only [IsTerminal,not_or] at t
          simpa [label,t.1,t.2,C] using h
    have card := Finset.card_le_card_of_injOn _ map (fun _ ha _ hb eq => label_inj I ha hb eq)
    have hhost : H.card ≤ Fintype.card HostKey := host_bound I _
    simp only [Finset.card_disjSum,Finset.card_product,Finset.card_univ,Fintype.card_bool] at card
    have hchild := ih (z%length I d); change C.card ≤ width d at hchild
    unfold width at hchild ⊢; rw [Nat.succ_mul]; omega

noncomputable def decomposition (d : ℕ) : PathDecomposition (skeleton (T I) d) where
  length := length I d
  bag j := here I d j
  vertex_mem_bag e := ⟨⟨(interval I d e).lo,(bounds I d e).1.trans_lt (bounds I d e).2⟩,
    (mem_here I).mpr ⟨le_rfl,(bounds I d e).1⟩⟩
  edge_mem_bag := by
    intro u v h
    have edge {u v : Event (T I) d} (h : arc (T I) d u v ∨ ∃ i, u = endpoint (T I) d i false ∧ v = endpoint (T I) d i true) :
        ∃ j : Fin (length I d), u ∈ here I d j ∧ v ∈ here I d j := by
      have covered : ∃ z, (interval I d u).At z ∧ (interval I d v).At z := by
        rcases h with h | ⟨i,rfl,rfl⟩; exact arc_cover I d h; exact ends_cover I d i
      obtain ⟨z,a,b⟩ := covered
      exact ⟨⟨z,a.2.trans_lt (bounds I d u).2⟩,(mem_here I).mpr a,(mem_here I).mpr b⟩
    change (SimpleGraph.fromRel _).Adj u v at h
    rcases (SimpleGraph.fromRel_adj _ _ _).mp h with ⟨_,fwd | back⟩
    · exact edge fwd
    · obtain ⟨j,a,b⟩ := edge back; exact ⟨j,b,a⟩
  bag_indices_interval := by
    rintro e i j k ⟨ij,jk,hi,hk⟩
    change i.val ≤ j.val at ij; change j.val ≤ k.val at jk
    exact (mem_here I).mpr ⟨((mem_here I).mp hi).1.trans ij,jk.trans ((mem_here I).mp hk).2⟩

private abbrev scale := 20 * (I.bits.length + 10)

private lemma one_level_size : (lastBag I+1)*capacity I ≤ scale I ^ 8 := by
  let n := I.bits.length
  let q := scale I
  have input : I.m + I.b ≤ n := by
    simp [n,Instance.bits,Lax429075.Encoding.encodeNat]; omega
  have hn : nameLength I ≤ items I := Nat.clog_le_of_le_pow (Nat.lt_two_pow_self (n := items I)).le
  have stride₁ : itemsStride I ≤ q := by dsimp [itemsStride,q,scale,n,items] at *; omega
  have stride₂ : binStride I ≤ q := by dsimp [binStride,q,scale,n,items] at *; omega
  have radix₁ : radix I+1 ≤ q := by dsimp [radix,q,scale,n,items] at *; omega
  have iq : items I+2 ≤ q := by dsimp [q,scale,n,items] at *; omega
  have bq : I.b+2 ≤ q := by dsimp [q,scale,n] at *; omega
  have mq : 2*I.m ≤ q := by dsimp [q,scale,n] at *; omega
  have large : 10 ≤ q := by dsimp [q,scale]; omega
  have stage : stages I+2 ≤ q^2 := by
    have := Nat.mul_le_mul (show items I ≤ q by omega) (show nameLength I+2 ≤ q by omega)
    have := I.nonempty
    dsimp [stages,items] at *; nlinarith
  have slot : slots I+2 ≤ q^2 := by
    have := Nat.mul_le_mul mq bq
    have := I.nonempty
    dsimp [slots] at *; nlinarith
  have track (u v : ℕ) (hu : u ≤ q^2) : trackIndex (binStride I) v u + 1 ≤ q^5 := by
    have a := Nat.mul_le_mul ((Nat.div_le_self u v).trans hu) stride₂
    have b := (Nat.mod_le u v).trans hu
    have pow₁ : q^2 ≤ q^3 := Nat.pow_le_pow_right (by omega) (by decide)
    have pow₂ : 3*q^3 ≤ q^4 := by rw [pow_succ]; nlinarith only [Nat.mul_le_mul_right (q^3) (show 3 ≤ q by omega)]
    have pow₃ : q^4 ≤ q^5 := Nat.pow_le_pow_right (by omega) (by decide)
    change (u/v)*(binStride I) ≤ q^2*q at a
    rw [← pow_succ] at a; change (u/v)*(binStride I) ≤ q^3 at a
    have hp : 0 < q^3 := pow_pos (by omega) _
    dsimp [trackIndex]; omega
  have hostlen : lastBag I+1 ≤ q^5 := by
    have item := Nat.mul_le_mul (show items I+1 ≤ q by omega) stride₁
    have pos : 0 < itemsStride I := by dsimp [itemsStride]; omega
    have pow : q^2 ≤ q^5 := Nat.pow_le_pow_right (by omega) (by decide)
    have i : items I*itemsStride I + 1 ≤ q^5 := by rw [Nat.add_mul,one_mul,←sq] at item; omega
    have left := track _ (3*nameLength I) stage
    have right := track _ (2*I.b) slot
    dsimp [lastBag,nt,st]; omega
  have cap : capacity I ≤ q^3 := by
    have r := Nat.mul_le_mul radix₁ (show radix I ≤ q by omega)
    have pq := Nat.mul_le_mul_right (q^2) (show 6 ≤ q by omega)
    rw [←sq] at r
    dsimp [capacity]; rw [pow_succ q 2]; nlinarith
  simpa only [←pow_add] using Nat.mul_le_mul hostlen cap

lemma length_bound (d : ℕ) : length I d ≤ scale I ^ (8*d) := by
  induction d with
  | zero => simp [length]
  | succ d ih =>
    rw [length,←Nat.mul_assoc,Nat.mul_succ,pow_add,Nat.mul_comm (_^_) (_^8)]
    exact Nat.mul_le_mul (one_level_size I) ih

/--
---
conclusion: Lax833301.SkeletonOutput.bounded_bags
---
In the base layout, the name and size tracks meet at every bin boundary, and
different items occupy disjoint ranges. At the next depth, keep both child
terminals in the host interval and reserve a private block there for internal
events. Each bag contains at most two vertices per host event and one child
bag. The number of reserved blocks in each host is polynomial in the input.
-/
theorem bounded_bags (d : ℕ) :
    ∃ h k : ℕ, ∀ I : Instance, ∃ D : PathDecomposition (skeleton (template I) d),
      (∀ j, (D.bag j).card ≤ h) ∧ D.length ≤ (20*(I.bits.length+10))^k :=
  ⟨width d,8*d,fun I => ⟨decomposition I d,fun j => width_bound I d j, length_bound I d⟩⟩

end Lax833301Proofs.ExpandedBags
