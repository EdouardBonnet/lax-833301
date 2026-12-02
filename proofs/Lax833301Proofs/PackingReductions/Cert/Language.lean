import Mathlib.Data.Nat.Size
import Mathlib.Data.Nat.Pairing
import Mathlib.Data.List.Dedup
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Lax833301Proofs.PackingReductions.Core

/- Adapted from Dominik Peters, HardnessReductionsLean, revision 786ea48.
   The MIT license and copyright notice appear in the repository LICENSE. -/

set_option autoImplicit true


namespace Lax833301Proofs.PackingReductions
namespace Cert

/-- First-order instance types. -/
inductive Ty : Type where
  | nat
  | bool
  | pair : Ty → Ty → Ty
  | list : Ty → Ty
deriving DecidableEq, Repr

/-- Interpretation of the type universe. Reducible so that instances on the
underlying types (arithmetic, coercions, numerals) apply directly. -/
@[reducible] def Ty.denote : Ty → Type
  | .nat => ℕ
  | .bool => Bool
  | .pair t₁ t₂ => t₁.denote × t₂.denote
  | .list t => List t.denote

/-- Elements of `zipIdx` come from the list, with in-range indices. -/
theorem mem_zipIdx_bounds {α : Type*} {l : List α} {x : α × ℕ} (hx : x ∈ l.zipIdx) :
    x.1 ∈ l ∧ x.2 < l.length := by
  rw [List.mem_zipIdx_iff_getElem?] at hx
  obtain ⟨h, heq⟩ := List.getElem?_eq_some_iff.mp hx
  exact ⟨heq ▸ List.getElem_mem h, h⟩

/-- An "each element with its index" computation over a list is an indexed
family over its positions: `List.zipIdx` and `List.ofFn` are inverse views. -/
theorem map_zipIdx_eq_ofFn {α β : Type*} (l : List α) (f : α → ℕ → β) :
    (l.zipIdx.map fun p ↦ f p.1 p.2) = List.ofFn fun j : Fin l.length ↦ f l[(j : ℕ)] (j : ℕ) :=
  List.ext_getElem (by simp) fun i h₁ h₂ ↦ by simp

/-- Summing an "each element with its index" computation, as a sum over
positions. -/
theorem sum_map_zipIdx {α : Type*} (l : List α) (f : α → ℕ → ℕ) :
    (l.zipIdx.map fun p ↦ f p.1 p.2).sum = ∑ j : Fin l.length, f l[(j : ℕ)] (j : ℕ) := by
  rw [map_zipIdx_eq_ofFn, List.sum_ofFn]

private theorem filter_zipIdx_eq_singleton_aux {α : Type*} (l : List α) (s k : ℕ)
    (h : k < l.length) : ((l.zipIdx s).filter fun q ↦ decide (q.2 = s + k)) = [(l[k], s + k)] := by
  induction l generalizing s k with
  | nil => simp at h
  | cons a t ih =>
    rw [show (a :: t).zipIdx s = (a, s) :: t.zipIdx (s + 1) from rfl]
    match k with
    | 0 =>
      rw [List.filter_cons_of_pos (by simp),
        List.filter_eq_nil_iff.mpr fun q hq ↦ by
          have := List.le_snd_of_mem_zipIdx hq
          simp only [decide_eq_true_eq]
          omega]
      simp
    | k + 1 =>
      have hk : k < t.length := by simp only [List.length_cons] at h; omega
      rw [List.filter_cons_of_neg (by simp), show s + (k + 1) = s + 1 + k by omega, ih (s + 1) k hk]
      simp

/-- Enumerating commutes with a map on the elements — the positions do not
move — so a filter-then-map over the enumeration of a mapped list is one over
the enumeration of the original. This is the transport that lets a certificate
compare its output with a construction carried out on decoded elements. -/
theorem filter_map_zipIdx {α β γ : Type*} (l : List α) (f : α → β) (s : ℕ)
    (p : β × ℕ → Bool) (F : β × ℕ → γ) :
    (((l.map f).zipIdx s).filter p).map F
      = ((l.zipIdx s).filter fun q ↦ p (f q.1, q.2)).map fun q ↦ F (f q.1, q.2) := by
  induction l generalizing s with
  | nil => rfl
  | cons a t ih =>
    rw [List.map_cons,
      show (f a :: t.map f).zipIdx s = (f a, s) :: (t.map f).zipIdx (s + 1) from rfl,
      show (a :: t).zipIdx s = (a, s) :: t.zipIdx (s + 1) from rfl,
      List.filter_cons, List.filter_cons]
    by_cases h : p (f a, s) = true
    · rw [if_pos h, if_pos h, List.map_cons, List.map_cons, ih]
    · rw [if_neg h, if_neg h, ih]

/-- Reading a value out of a list, in a language with no indexing primitive:
filtering the enumeration by position leaves exactly the element there. -/
theorem filter_zipIdx_eq_singleton {α : Type*} {l : List α} {k : ℕ} (h : k < l.length) :
    (l.zipIdx.filter fun q ↦ decide (q.2 = k)) = [(l[k], k)] := by
  have h0 := filter_zipIdx_eq_singleton_aux l 0 k h
  rwa [Nat.zero_add] at h0

private theorem filter_zipIdx_lastOcc_aux {α : Type*} [DecidableEq α] (l : List α) (s : ℕ) :
    ((l.zipIdx s).filter fun q ↦
        (l.zipIdx s).all fun r ↦ !(decide (q.2 < r.2) && decide (r.1 = q.1))).map
      Prod.fst = l.dedup := by
  induction l generalizing s with
  | nil => rfl
  | cons a t ih =>
    rw [List.zipIdx_cons, List.filter_cons]
    have hfst : ∀ r : α × ℕ, r ∈ t.zipIdx (s + 1) → r.1 ∈ t := fun r hr ↦
      List.zipIdx_map_fst (s + 1) t ▸ List.mem_map_of_mem hr
    have htail : ∀ q ∈ t.zipIdx (s + 1),
        (((a, s) :: t.zipIdx (s + 1)).all fun r ↦
            !(decide (q.2 < r.2) && decide (r.1 = q.1)))
          = (t.zipIdx (s + 1)).all fun r ↦ !(decide (q.2 < r.2) && decide (r.1 = q.1)) := by
      intro q hq
      have hq2 : s + 1 ≤ q.2 := List.le_snd_of_mem_zipIdx hq
      rw [List.all_cons, decide_eq_false (show ¬(q.2 < s) by omega), Bool.false_and,
        Bool.not_false, Bool.true_and]
    by_cases hmem : a ∈ t
    · have hhead : ¬((((a, s) :: t.zipIdx (s + 1)).all fun r ↦
          !(decide (s < r.2) && decide (r.1 = a))) = true) := by
        rw [← List.zipIdx_map_fst (s + 1) t] at hmem
        obtain ⟨r, hr, hra⟩ := List.mem_map.mp hmem
        intro hall
        have h := List.all_eq_true.mp hall r (List.mem_cons_of_mem _ hr)
        rw [decide_eq_true (show s < r.2 by have := List.le_snd_of_mem_zipIdx hr; omega),
          decide_eq_true hra, Bool.true_and, Bool.not_true] at h
        exact Bool.false_ne_true h
      rw [if_neg hhead, List.filter_congr htail, ih (s + 1), List.dedup_cons_of_mem hmem]
    · have hhead : (((a, s) :: t.zipIdx (s + 1)).all fun r ↦
          !(decide (s < r.2) && decide (r.1 = a))) = true := by
        rw [List.all_eq_true]
        rintro r hr
        rcases List.mem_cons.mp hr with rfl | hr'
        · rw [decide_eq_false (lt_irrefl s), Bool.false_and, Bool.not_false]
        · rw [decide_eq_false (show ¬(r.1 = a) from fun h ↦ hmem (h ▸ hfst r hr')),
            Bool.and_false, Bool.not_false]
      rw [if_pos hhead, List.map_cons, List.filter_congr htail, ih (s + 1),
        List.dedup_cons_of_notMem hmem]

/-- The last-occurrence filter computes `List.dedup`: keeping exactly the
enumerated positions whose value never recurs later leaves each distinct value
once. (Mathlib's `dedup` keeps *last* occurrences, which is why the test looks
forward, not back.) -/
theorem filter_zipIdx_lastOcc_map_fst_eq_dedup {α : Type*} [DecidableEq α] (l : List α) :
    ((l.zipIdx.filter fun q ↦
        l.zipIdx.all fun r ↦ !(decide (q.2 < r.2) && decide (r.1 = q.1))).map
      Prod.fst) = l.dedup :=
  filter_zipIdx_lastOcc_aux l 0

/-- Programs of the builder language: syntactic certificates that an instance
transformation is polynomial-time by construction. -/
inductive Code : Ty → Ty → Type where
  /-- Identity. -/
  | id : Code σ σ
  /-- Sequential composition (diagrammatic order). -/
  | comp : Code σ τ → Code τ ρ → Code σ ρ
  /-- First projection. -/
  | fst : Code (.pair τ₁ τ₂) τ₁
  /-- Second projection. -/
  | snd : Code (.pair τ₁ τ₂) τ₂
  /-- Pairing (with implicit duplication of the input). -/
  | pair : Code σ τ₁ → Code σ τ₂ → Code σ (.pair τ₁ τ₂)
  /-- A constant output. -/
  | const : (t : Ty) → t.denote → Code σ t
  /-- Branching on a computed condition. -/
  | branch : Code σ .bool → Code σ τ → Code σ τ → Code σ τ
  /-- Addition of binary naturals. -/
  | natAdd : Code (.pair .nat .nat) .nat
  /-- Truncated subtraction of binary naturals. -/
  | natSub : Code (.pair .nat .nat) .nat
  /-- Multiplication of binary naturals (grade-school cost). -/
  | natMul : Code (.pair .nat .nat) .nat
  /-- Comparison of binary naturals. -/
  | natLe : Code (.pair .nat .nat) .bool
  /-- Length of a list (as a binary natural). -/
  | listLen : Code (.list τ) .nat
  /-- Mapping a program over a list. -/
  | listMap : Code σ τ → Code (.list σ) (.list τ)
  /-- Boolean negation. -/
  | boolNot : Code .bool .bool
  /-- Boolean conjunction. -/
  | boolAnd : Code (.pair .bool .bool) .bool
  /-- Boolean disjunction. -/
  | boolOr : Code (.pair .bool .bool) .bool
  /-- Equality test on binary naturals. -/
  | natEq : Code (.pair .nat .nat) .bool
  /-- The singleton list. -/
  | listSingle : Code τ (.list τ)
  /-- List concatenation. -/
  | listAppend : Code (.pair (.list τ) (.list τ)) (.list τ)
  /-- Flattening a list of lists. -/
  | listJoin : Code (.list (.list τ)) (.list τ)
  /-- Filtering a list by a computed predicate. -/
  | listFilter : Code σ .bool → Code (.list σ) (.list σ)
  /-- Mapping a program over a list with an environment threaded through:
  the fundamental binder-free "loop body with context". -/
  | listMapEnv : Code (.pair ρ σ) τ → Code (.pair ρ (.list σ)) (.list τ)
  /-- Pairing each element with its position index (as a binary natural). -/
  | listEnum : Code (.list τ) (.list (.pair τ .nat))
  /-- Sum of a list of binary naturals — the one aggregate combinator. A
  general fold is deliberately impossible (it would break the blanket
  polynomial theorem); an individually-charged sum is safe because the sum's
  bit-length is bounded by the list's total bit content (`sum_size_le`). -/
  | listSum : Code (.list .nat) .nat

namespace Code

/-- Evaluation of programs. -/
def eval : Code σ τ → σ.denote → τ.denote
  | .id, x => x
  | .comp f g, x => eval g (eval f x)
  | .fst, (a, _) => a
  | .snd, (_, b) => b
  | .pair f g, x => (eval f x, eval g x)
  | .const _ v, _ => v
  | .branch b f g, x => if eval b x then eval f x else eval g x
  | .natAdd, (a, b) => a + b
  | .natSub, (a, b) => a - b
  | .natMul, (a, b) => a * b
  | .natLe, (a, b) => decide (a ≤ b)
  | .listLen, l => l.length
  | .listMap f, l => l.map (eval f)
  | .boolNot, b => !b
  | .boolAnd, (a, b) => a && b
  | .boolOr, (a, b) => a || b
  | .natEq, (a, b) => decide (a = b)
  | .listSingle, a => [a]
  | .listAppend, (l₁, l₂) => l₁ ++ l₂
  | .listJoin, l => l.flatten
  | .listFilter p, l => l.filter (fun a ↦ eval p a)
  | .listMapEnv f, (e, l) => l.map (fun a ↦ eval f (e, a))
  | .listEnum, l => l.zipIdx
  | .listSum, l => l.sum

/-- Cartesian product of two lists, derived from `listMapEnv` and `listJoin`:
`(l₁, l₂) ↦ [(a, b) | a ∈ l₁, b ∈ l₂]`. -/
def cross : Code (.pair (.list σ) (.list τ)) (.list (.pair σ τ)) :=
  .comp (.pair .snd .fst)
    (.comp (.listMapEnv (.comp (.pair .snd .fst) (.listMapEnv .id))) .listJoin)

/-- Exchange the components of a pair. The program that turns a symmetric
relation given by one orientation of each pair into both — a graph's edge list
into a digraph's arc list, say. -/
def swap : Code (.pair σ τ) (.pair τ σ) := .pair .snd .fst

/-- Inequality test on binary naturals. -/
def natNe : Code (.pair .nat .nat) .bool := .comp .natEq .boolNot

/-- Strict order test on binary naturals. -/
def natLt : Code (.pair .nat .nat) .bool :=
  .comp (.comp (.pair .snd .fst) .natLe) .boolNot

/-- Mathlib's pairing bijection `Nat.pair` as a program:
`(a, b) ↦ if a < b then b * b + a else a * a + a + b`.

This is the naming device for gadget constructions in the concrete layer.
Fresh names in the mathematical layer are *tagged tuples* of input objects
(`Sum.inr (i, k)` and the like); a concrete instance has only `ℕ` labels, so
the tags have to be realized as numbers, and an injective pairing is what
makes that realization faithful. Squaring costs one doubling of bit length,
which is why the labels stay honest under the size discipline. -/
def natPair : Code (.pair .nat .nat) .nat :=
  .branch natLt
    (.comp (.pair (.comp (.pair .snd .snd) .natMul) .fst) .natAdd)
    (.comp (.pair (.comp (.pair (.comp (.pair .fst .fst) .natMul) .fst) .natAdd) .snd)
      .natAdd)

/-- Componentwise equality test on pairs of binary naturals (index pairs). -/
def natPairEq : Code (.pair (.pair .nat .nat) (.pair .nat .nat)) .bool :=
  .comp (.pair (.comp (.pair (.comp .fst .fst) (.comp .snd .fst)) .natEq)
               (.comp (.pair (.comp .fst .snd) (.comp .snd .snd)) .natEq)) .boolAnd

/-- Boolean inequality (exclusive or). -/
def boolNe : Code (.pair .bool .bool) .bool :=
  .comp (.pair (.comp (.pair .fst (.comp .snd .boolNot)) .boolAnd)
               (.comp (.pair (.comp .fst .boolNot) .snd) .boolAnd)) .boolOr

/-- Cons: prepend the result of one program to a computed list, derived from
`listSingle` and `listAppend`. -/
def cons (a : Code σ τ) (l : Code σ (.list τ)) : Code σ (.list τ) :=
  .comp (.pair (.comp a .listSingle) l) .listAppend

/-- Applied addition: `natAdd` fed by two computed summands. Point-free index
arithmetic is unreadable without the applied forms. -/
def add (a b : Code σ .nat) : Code σ .nat := .comp (.pair a b) .natAdd

/-- Applied multiplication. -/
def mul (a b : Code σ .nat) : Code σ .nat := .comp (.pair a b) .natMul

/-- Applied strict comparison. -/
def lt (a b : Code σ .nat) : Code σ .bool := .comp (.pair a b) Code.natLt

/-- Applied conjunction. -/
def and (a b : Code σ .bool) : Code σ .bool := .comp (.pair a b) .boolAnd

/-- Applied concatenation. -/
def append (l₁ l₂ : Code σ (.list τ)) : Code σ (.list τ) :=
  .comp (.pair l₁ l₂) .listAppend

/-- The positions of a list, as a list of binary naturals: `l ↦ [0, 1, …]`.
The language has no `range` primitive — positions are read off the
enumeration, which is the only thing that can produce them. -/
def indices : Code (.list τ) (.list .nat) := .comp .listEnum (.listMap .snd)

/-- Emptiness of a computed list. The shape every branch condition of the form
"nothing violates the test" takes: filter out the offenders, then ask whether
any survived. -/
def isNil {σ τ : Ty} (l : Code σ (.list τ)) : Code σ .bool :=
  .comp (.pair (.comp l .listLen) (.const .nat 0)) .natEq

/-- **Filter-then-map with an environment in scope.** `listFilter`'s predicate
cannot see the environment, so every annex that filters against a computed
quantity has had to hand-roll the `listMapEnv`-of-`branch`-then-`listJoin`
idiom. This is that idiom, once: elements failing `test` emit `[]`, survivors
emit `[f a]`, and the flattening concatenates. -/
def filterMapEnv {ε τ τ' : Ty} (test : Code (.pair ε τ) .bool)
    (f : Code (.pair ε τ) τ') : Code (.pair ε (.list τ)) (.list τ') :=
  .comp (.listMapEnv (.branch test (.comp f .listSingle) (.const (.list τ') [])))
    .listJoin

/-- Filtering with an environment in scope, the survivors passed through
unchanged. -/
def filterEnv {ε τ : Ty} (test : Code (.pair ε τ) .bool) :
    Code (.pair ε (.list τ)) (.list τ) :=
  filterMapEnv test .snd

/-- The strict-prefix test: with an index `j` riding in the environment, an
enumerated element `(a, i)` survives exactly when `i < j`. -/
def prefixTest : Code (.pair .nat (.pair τ .nat)) .bool :=
  .comp (.comp (.pair .fst (.comp .snd .snd)) .natLe) .boolNot

/-- Keep-at-position test: with an index `k` in the environment, an enumerated
element `(a, i)` survives exactly when `i = k`. -/
def nthTest : Code (.pair .nat (.pair τ .nat)) .bool :=
  .comp (.pair (.comp .snd .snd) .fst) .natEq

/-- The element of a list at a position, as a one-element list — empty when
the position is out of range. The language has no indexing primitive: the
enumeration is filtered down to the wanted position instead. -/
def listNth : Code (.pair (.list τ) .nat) (.list τ) :=
  .comp (.pair .snd (.comp .fst .listEnum))
    (.comp (filterEnv nthTest) (.listMap .fst))

/-- The later-equal test behind `dedupBy`: with the reference element `(a, p)`
in the environment, an enumerated element `(b, i)` survives when it sits
strictly later (`p < i`) and `eq` judges `b` equal to `a`. -/
def laterEqTest (eq : Code (.pair τ τ) .bool) :
    Code (.pair (.pair τ .nat) (.pair τ .nat)) .bool :=
  .comp (.pair (.comp (.pair (.comp .fst .snd) (.comp .snd .snd)) natLt)
               (.comp (.pair (.comp .snd .fst) (.comp .fst .fst)) eq))
    .boolAnd

/-- Deduplication by an equality test, keeping *last* occurrences — exactly
mathlib's `List.dedup` (`dedupBy_eval`). Keep-or-drop over the enumeration: a
position survives iff no later position holds an equal value. The language has
no type-generic equality, so the test is a parameter (`natEq` for labels). -/
def dedupBy (eq : Code (.pair τ τ) .bool) : Code (.list τ) (.list τ) :=
  .comp (.pair .listEnum .listEnum)
    (filterMapEnv
      (.comp (.pair (.comp (.comp (.pair .snd .fst) (filterEnv (laterEqTest eq))) .listLen)
               (.const .nat 0)) .natEq)
      (.comp .snd .fst))

end Code

/-- Resolving a `branch` whose condition is known true. -/
theorem branch_eval_true {σ τ : Ty} {b : Code σ .bool} (f g : Code σ τ)
    {x : σ.denote} (h : b.eval x = true) :
    (Code.branch b f g).eval x = f.eval x := by
  have he : (Code.branch b f g).eval x
      = if b.eval x = true then f.eval x else g.eval x := rfl
  rw [he, if_pos h]

/-- `Code.isNil` decides emptiness. -/
theorem isNil_eval_true {σ τ : Ty} (l : Code σ (.list τ)) (x : σ.denote) :
    (Code.isNil l).eval x = true ↔ l.eval x = [] := by
  have h : (Code.isNil l).eval x = decide ((l.eval x).length = 0) := rfl
  rw [h, decide_eq_true_iff, List.length_eq_zero_iff]

/-- Resolving a `branch` whose condition is known false. -/
theorem branch_eval_false {σ τ : Ty} {b : Code σ .bool} (f g : Code σ τ)
    {x : σ.denote} (h : b.eval x = false) :
    (Code.branch b f g).eval x = g.eval x := by
  have he : (Code.branch b f g).eval x
      = if b.eval x = true then f.eval x else g.eval x := rfl
  rw [he, if_neg (by rw [h]; exact Bool.false_ne_true)]

/-- The keep-or-drop idiom computes a filter, and the kept elements may be
transformed on the way out: mapping a `branch` that emits `[f a]` or `[]` and
flattening is exactly filter-then-map. -/
theorem flatten_map_ite_eq_map_filter {α β : Type*} (l : List α) (p : α → Bool)
    (f : α → β) :
    (l.map fun a ↦ if p a = true then [f a] else []).flatten = (l.filter p).map f := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.map_cons, List.flatten_cons, ih, List.filter_cons]
    by_cases h : p a = true
    · rw [if_pos h, if_pos h, List.map_cons, List.cons_append, List.nil_append]
    · rw [if_neg h, if_neg h, List.nil_append]

/-- The keep-or-drop idiom computes a filter: mapping a `branch` that emits
`[a]` or `[]` and flattening is exactly `List.filter`. -/
theorem flatten_map_ite_eq_filter {α : Type*} (l : List α) (p : α → Bool) :
    (l.map fun a ↦ if p a = true then [a] else []).flatten = l.filter p := by
  have h := flatten_map_ite_eq_map_filter l p id
  rwa [List.map_id] at h

/-- `Code.boolNe` decides boolean inequality. -/
theorem boolNe_eval_true (a b : Bool) : Code.boolNe.eval (a, b) = true ↔ a ≠ b := by
  cases a <;> cases b <;> simp [Code.boolNe, Code.eval]

/-- Membership in the derived Cartesian-product combinator `Code.cross`. -/
theorem mem_cross_eval {σ τ : Ty} (l₁ : List σ.denote) (l₂ : List τ.denote)
    (q : (Ty.pair σ τ).denote) :
    q ∈ (Code.cross (σ := σ) (τ := τ)).eval (l₁, l₂) ↔ q.1 ∈ l₁ ∧ q.2 ∈ l₂ := by
  have h : (Code.cross (σ := σ) (τ := τ)).eval (l₁, l₂) =
      (l₁.map fun a ↦ l₂.map fun b ↦ (a, b)).flatten := rfl
  rw [h, List.mem_flatten]
  constructor
  · rintro ⟨L, hL, hq⟩
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hL
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hq
    exact ⟨ha, hb⟩
  · rintro ⟨h₁, h₂⟩
    exact ⟨l₂.map fun b ↦ (q.1, b), List.mem_map_of_mem h₁,
      List.mem_map_of_mem h₂⟩

/-- `Code.add` adds. -/
theorem add_eval {σ : Ty} (a b : Code σ .nat) (x : σ.denote) :
    (Code.add a b).eval x = a.eval x + b.eval x := rfl

/-- `Code.mul` multiplies. -/
theorem mul_eval {σ : Ty} (a b : Code σ .nat) (x : σ.denote) :
    (Code.mul a b).eval x = a.eval x * b.eval x := rfl

/-- `Code.indices` lists the positions of its input. -/
theorem indices_eval {τ : Ty} (l : List τ.denote) :
    (Code.indices (τ := τ)).eval l = List.range l.length := by
  have h : (Code.indices (τ := τ)).eval l = l.zipIdx.map Prod.snd := rfl
  rw [h, List.zipIdx_map_snd, ← List.range_eq_range']

/-- The length of a Cartesian product is the product of the lengths — which is
how a certificate builds an element list of a *prescribed* size out of the
lists it already has. -/
theorem length_cross_eval {σ τ : Ty} (l₁ : List σ.denote) (l₂ : List τ.denote) :
    ((Code.cross (σ := σ) (τ := τ)).eval (l₁, l₂)).length = l₁.length * l₂.length := by
  have h : (Code.cross (σ := σ) (τ := τ)).eval (l₁, l₂) =
      (l₁.map fun a ↦ l₂.map fun b ↦ (a, b)).flatten := rfl
  have hmap : (l₁.map (List.length ∘ fun a ↦ l₂.map fun b ↦ (a, b)))
      = l₁.map fun _ ↦ l₂.length :=
    List.map_congr_left fun a _ ↦ by simp
  rw [h, List.length_flatten, List.map_map, hmap, List.map_const', List.sum_replicate,
    smul_eq_mul]

/-- `Code.natPairEq` decides equality of index pairs. -/
theorem natPairEq_eval_true (p q : ℕ × ℕ) :
    Code.natPairEq.eval (p, q) = true ↔ p = q := by
  obtain ⟨a, b⟩ := p
  obtain ⟨c, d⟩ := q
  have h : Code.natPairEq.eval ((a, b), (c, d)) =
      (decide (a = c) && decide (b = d)) := rfl
  rw [h, Bool.and_eq_true, decide_eq_true_iff, decide_eq_true_iff, Prod.mk.injEq]

/-- `Code.natLt` decides the strict order. -/
theorem natLt_eval_true (a b : ℕ) : Code.natLt.eval (a, b) = true ↔ a < b := by
  have h : Code.natLt.eval (a, b) = !decide (b ≤ a) := rfl
  rw [h, Bool.not_eq_true', decide_eq_false_iff_not, Nat.not_le]

/-- `Code.natLt`, as a `decide`. -/
theorem natLt_eval (a b : ℕ) : Code.natLt.eval (a, b) = decide (a < b) := by
  have h : Code.natLt.eval (a, b) = !decide (b ≤ a) := rfl
  rw [h, ← decide_not, decide_eq_decide]
  exact Nat.not_le

/-- `Code.lt` decides the strict order on its two computed arguments. -/
theorem lt_eval_true {σ : Ty} (a b : Code σ .nat) (x : σ.denote) :
    (Code.lt a b).eval x = true ↔ a.eval x < b.eval x :=
  natLt_eval_true _ _

/-- `Code.and` decides the conjunction of its two computed arguments. -/
theorem and_eval_true {σ : Ty} (a b : Code σ .bool) (x : σ.denote) :
    (Code.and a b).eval x = true ↔ a.eval x = true ∧ b.eval x = true := by
  have h : (Code.and a b).eval x = (a.eval x && b.eval x) := rfl
  rw [h, Bool.and_eq_true]

/-- `Code.swap` exchanges the components. -/
theorem swap_eval {σ τ : Ty} (x : (Ty.pair σ τ).denote) :
    (Code.swap (σ := σ) (τ := τ)).eval x = (x.2, x.1) := rfl

/-- `Code.append` concatenates. -/
theorem append_eval {σ τ : Ty} (l₁ l₂ : Code σ (.list τ)) (x : σ.denote) :
    (Code.append l₁ l₂).eval x = l₁.eval x ++ l₂.eval x := rfl

/-- `Code.filterMapEnv` filters against `test` and maps the survivors through
`f`, both with the environment in scope. -/
theorem filterMapEnv_eval {ε τ τ' : Ty} (test : Code (.pair ε τ) .bool)
    (f : Code (.pair ε τ) τ') (e : ε.denote) (l : List τ.denote) :
    (Code.filterMapEnv test f).eval (e, l)
      = (l.filter fun a ↦ test.eval (e, a)).map fun a ↦ f.eval (e, a) := by
  have h : (Code.filterMapEnv test f).eval (e, l) =
      (l.map fun a ↦ if test.eval (e, a) = true then [f.eval (e, a)] else []).flatten :=
    rfl
  rw [h, flatten_map_ite_eq_map_filter]

/-- Membership in a `filterMapEnv`: the images of the elements that pass. -/
theorem mem_filterMapEnv_eval {ε τ τ' : Ty} (test : Code (.pair ε τ) .bool)
    (f : Code (.pair ε τ) τ') (e : ε.denote) (l : List τ.denote) (y : τ'.denote) :
    y ∈ (Code.filterMapEnv test f).eval (e, l) ↔
      ∃ a ∈ l, test.eval (e, a) = true ∧ f.eval (e, a) = y := by
  rw [filterMapEnv_eval, List.mem_map]
  constructor
  · rintro ⟨a, ha, rfl⟩
    obtain ⟨ha, ht⟩ := List.mem_filter.mp ha
    exact ⟨a, ha, ht, rfl⟩
  · rintro ⟨a, ha, ht, rfl⟩
    exact ⟨a, List.mem_filter.mpr ⟨ha, ht⟩, rfl⟩

/-- `Code.filterEnv` filters, with the environment in scope. -/
theorem filterEnv_eval {ε τ : Ty} (test : Code (.pair ε τ) .bool)
    (e : ε.denote) (l : List τ.denote) :
    (Code.filterEnv test).eval (e, l) = l.filter fun a ↦ test.eval (e, a) := by
  rw [Code.filterEnv, filterMapEnv_eval]
  exact List.map_id _

/-- `Code.natPair` computes mathlib's pairing bijection — in particular it is
injective, which is what fresh-name constructions need. -/
theorem natPair_eval (a b : ℕ) : Code.natPair.eval (a, b) = Nat.pair a b := by
  have h : Code.natPair.eval (a, b) =
      if Code.natLt.eval (a, b) = true then b * b + a else a * a + a + b := rfl
  rw [h, Nat.pair]
  by_cases hab : a < b
  · rw [if_pos ((natLt_eval_true a b).mpr hab), if_pos hab]
  · rw [if_neg (fun hc ↦ hab ((natLt_eval_true a b).mp hc)), if_neg hab]

/-- `Code.prefixTest` decides the strict-prefix condition. -/
theorem prefixTest_eval {τ : Ty} (j : ℕ) (q : Ty.denote (.pair τ .nat)) :
    (Code.prefixTest (τ := τ)).eval (j, q) = decide (q.2 < j) := by
  have h : (Code.prefixTest (τ := τ)).eval (j, q) = !decide (j ≤ q.2) := rfl
  rw [h, ← decide_not, decide_eq_decide]
  exact Nat.not_le

/-- The prefix filter behind `Code.powEnum`: the elements of an enumerated list
whose index is below `j`. -/
theorem prefixTest_filterEnv_eval {τ : Ty} (j : ℕ) (L : List (Ty.denote (.pair τ .nat))) :
    (Code.filterEnv (Code.prefixTest (τ := τ))).eval (j, L) = L.filter fun q ↦ q.2 < j := by
  rw [filterEnv_eval]
  exact congrArg (fun p ↦ List.filter p L) (funext fun q ↦ prefixTest_eval j q)

/-- Counting the entries of `range m` below `j`. -/
theorem countP_range_lt (j : ℕ) : ∀ m : ℕ, ((List.range m).countP fun i ↦ i < j) = min j m
  | 0 => by simp
  | m + 1 => by
    rw [List.range_succ, List.countP_append, countP_range_lt j m]
    by_cases h : m < j <;> simp [h] <;> omega

/-- The prefix of an enumerated list strictly before position `j` has length
`j` — this is what lets `Code.powEnum` feed the exponent `j` to `natPowLen` as
a list length. -/
theorem length_filter_zipIdx_lt {α : Type*} (l : List α) (j : ℕ) :
    ((l.zipIdx.filter fun q ↦ q.2 < j).length) = min j l.length := by
  rw [← List.countP_eq_length_filter]
  have h : (l.zipIdx.countP fun q ↦ q.2 < j)
      = (l.zipIdx.map Prod.snd).countP fun i ↦ i < j := by
    rw [List.countP_map]; rfl
  rw [h, List.zipIdx_map_snd, ← List.range_eq_range', countP_range_lt]

/-- `Code.listNth` reads the element at an in-range position. -/
theorem listNth_eval {τ : Ty} {l : List τ.denote} {k : ℕ} (h : k < l.length) :
    (Code.listNth (τ := τ)).eval (l, k) = [l[k]] := by
  have h1 : (Code.listNth (τ := τ)).eval (l, k) =
      ((l.zipIdx.map fun q ↦ if decide (q.2 = k) = true then [q] else []).flatten).map
        Prod.fst := rfl
  rw [h1, flatten_map_ite_eq_filter, filter_zipIdx_eq_singleton h, List.map_cons,
    List.map_nil]

/-- `Code.listNth` reads *nothing* at an out-of-range position. The companion
of `listNth_eval`, and what makes the combinator a total `getElem?`: appending
a default to the result and reading position `0` of that is the language's
`getD`, which is how a program pads a short list (precedent: `padLit`, the
padding of a clause to three literals in `Nae3Sat/FromSat3/Code.lean`). -/
theorem listNth_eval_of_le {τ : Ty} {l : List τ.denote} {k : ℕ} (h : l.length ≤ k) :
    (Code.listNth (τ := τ)).eval (l, k) = [] := by
  have h1 : (Code.listNth (τ := τ)).eval (l, k) =
      ((l.zipIdx.map fun q ↦ if decide (q.2 = k) = true then [q] else []).flatten).map
        Prod.fst := rfl
  have hnil : (l.zipIdx.filter fun q ↦ decide (q.2 = k)) = [] :=
    List.filter_eq_nil_iff.mpr fun q hq hd ↦ by
      have hb := (mem_zipIdx_bounds hq).2
      have hk : q.2 = k := of_decide_eq_true hd
      omega
  rw [h1, flatten_map_ite_eq_filter, hnil, List.map_nil]

/-- `Code.dedupBy` computes mathlib's `List.dedup` whenever its parameter
computes equality (as `natEq` does, by `rfl`). -/
theorem dedupBy_eval {τ : Ty} [DecidableEq τ.denote] {eq : Code (.pair τ τ) .bool}
    (heq : ∀ a b : τ.denote, eq.eval (a, b) = decide (a = b)) (l : List τ.denote) :
    (Code.dedupBy eq).eval l = l.dedup := by
  have h1 : (Code.dedupBy eq).eval l =
      (l.zipIdx.map fun q ↦
        if decide (((l.zipIdx.map fun r ↦
              if (!decide (r.2 ≤ q.2) && eq.eval (r.1, q.1)) = true
              then [r] else []).flatten).length = 0) = true
        then [q.1] else []).flatten := rfl
  rw [h1, flatten_map_ite_eq_map_filter]
  have hcond : ∀ q ∈ l.zipIdx,
      (decide (((l.zipIdx.map fun r ↦
            if (!decide (r.2 ≤ q.2) && eq.eval (r.1, q.1)) = true
            then [r] else []).flatten).length = 0))
        = l.zipIdx.all fun r ↦ !(decide (q.2 < r.2) && decide (r.1 = q.1)) := by
    intro q _
    rw [flatten_map_ite_eq_filter]
    refine Bool.eq_iff_iff.mpr ?_
    rw [decide_eq_true_iff, List.length_eq_zero_iff, List.filter_eq_nil_iff,
      List.all_eq_true]
    constructor
    · intro h r hr
      have hh := h r hr
      by_cases hle : r.2 ≤ q.2
      · rw [decide_eq_false (Nat.not_lt.mpr hle), Bool.false_and, Bool.not_false]
      · rw [decide_eq_false hle, Bool.not_false, Bool.true_and, heq] at hh
        rw [Bool.eq_false_iff.mpr hh, Bool.and_false, Bool.not_false]
    · intro h r hr
      have hh := h r hr
      intro hc
      rw [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, Nat.not_le, heq] at hc
      rw [decide_eq_true hc.1, Bool.true_and, Bool.not_eq_true'] at hh
      exact Bool.false_ne_true (hh ▸ hc.2)
  rw [List.filter_congr hcond]
  exact filter_zipIdx_lastOcc_map_fst_eq_dedup l

end Cert
end Lax833301Proofs.PackingReductions
