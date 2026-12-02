import Mathlib.Algebra.BigOperators.Fin
import Lax833301Proofs.PackingReductions.Cert.Bridge
import Lax833301Proofs.PackingReductions.Logic.Sat

/- Adapted from Dominik Peters, HardnessReductionsLean, revision 786ea48.
   The MIT license and copyright notice appear in the repository LICENSE. -/

set_option autoImplicit true


namespace Lax833301Proofs.PackingReductions
namespace Cert

/-- Concrete SAT instances: a formula is a list of clauses; a clause is a list
of literals `(variable label, polarity)`. Every input is well-formed. -/
abbrev SatTy : Ty := .list (.list (.pair .nat .bool))

/-- The concrete literal type: `(variable label, polarity)`. -/
abbrev LitTy : Ty := .pair .nat .bool

/-- The concrete clause type: a list of literals. -/
abbrev ClauseTy : Ty := .list LitTy

/-- Decode a concrete SAT instance: variables are their labels. Total — any
list of lists of labelled literals is a CNF formula over `ℕ`. -/
def decodeSat (x : SatTy.denote) : SatInstance where
  V := ℕ
  φ := x.map (List.map fun p ↦ ⟨p.1, p.2⟩)

/-- Read a concrete literal `(label, polarity)` as a `Literal ℕ`. -/
def litOf (p : LitTy.denote) : Literal ℕ := ⟨p.1, p.2⟩

/-- The decoded formula, as a plain `CNF ℕ`. Definitionally `(decodeSat x).φ`,
but stated over `ℕ` instead of over the instance's variable *field*, which is
what lets the certificate proofs rewrite it: a rewrite under `(decodeSat x).V`
fails the motive check. -/
def decodeCNF (x : SatTy.denote) : CNF ℕ := x.map (List.map litOf)

/-- The decoded formula: the concrete clause list, read literal by literal. -/
theorem decodeSat_φ (x : SatTy.denote) : (decodeSat x).φ = decodeCNF x := rfl

/-- The decoded formula has one clause per concrete clause. -/
theorem length_decodeCNF (x : SatTy.denote) : (decodeCNF x).length = x.length :=
  List.length_map ..

/-- A clause of the decoded formula is the concrete clause, literal by
literal. -/
theorem getElem_decodeCNF (x : SatTy.denote) (j : ℕ) (hj : j < (decodeCNF x).length) :
    (decodeCNF x)[j] = (x[j]'(by rwa [length_decodeCNF] at hj)).map litOf :=
  List.getElem_map ..

/-- Literal occurrences of the decoded formula are the literals of the
enumerated concrete clauses — the transport a gadget certificate needs to match
a `CNF.Occ` existential against its own loop over `listEnum`. -/
theorem exists_occ_decodeCNF_iff (x : SatTy.denote) (Q : Literal ℕ → ℕ → Prop) :
    (∃ o : (decodeCNF x).Occ, Q ((decodeCNF x).occLit o) o.1.1)
      ↔ ∃ q ∈ x.zipIdx, ∃ p ∈ q.1, Q (litOf p) q.2 := by
  rw [CNF.exists_occ_iff]
  constructor
  · rintro ⟨j, hj, l, hl, hQ⟩
    have hjx : j < x.length := by rwa [length_decodeCNF] at hj
    rw [getElem_decodeCNF x j hj] at hl
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hl
    exact ⟨(x[j], j), List.mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem hjx),
      p, hp, hQ⟩
  · rintro ⟨q, hq, p, hp, hQ⟩
    rw [List.mem_zipIdx_iff_getElem?] at hq
    obtain ⟨hjx, hqe⟩ := List.getElem?_eq_some_iff.mp hq
    have hj : q.2 < (decodeCNF x).length := by rwa [length_decodeCNF]
    refine ⟨q.2, hj, litOf p, ?_, hQ⟩
    rw [getElem_decodeCNF x q.2 hj]
    exact List.mem_map.mpr ⟨p, by rw [hqe]; exact hp, rfl⟩

/-- The variable labels of the formula, deduplicated. -/
def varsCode : Code SatTy (.list .nat) :=
  .comp (.comp .listJoin (.listMap .fst)) (Code.dedupBy .natEq)

/-- The variable list a certificate uses: the labels occurring anywhere in the
formula, deduplicated. -/
def vsOf (x : SatTy.denote) : List ℕ := (x.flatten.map Prod.fst).dedup

theorem varsCode_eval (x : SatTy.denote) : varsCode.eval x = vsOf x := by
  have h : varsCode.eval x = (Code.dedupBy .natEq).eval (x.flatten.map Prod.fst) := rfl
  rw [h, dedupBy_eval (fun _ _ ↦ rfl)]
  rfl

/-- The variable list has no duplicates — which is what makes a label's
position in it unique, and so `varSlot` a faithful naming. -/
theorem nodup_vsOf (x : SatTy.denote) : (vsOf x).Nodup := List.nodup_dedup _

/-- **The program's variable list is the mathematical layer's**, on the nose
and in the same order. A construction that indexes variables *positionally* —
relabeling into `Fin n` through `varSlot (cnfVars φ)` — needs exactly this:
membership would not be enough, since the certificate must reproduce each
variable's position, not merely its presence. -/
theorem cnfVars_decodeCNF (x : SatTy.denote) : cnfVars (decodeCNF x) = vsOf x := by
  rw [cnfVars_eq_dedup, vsOf, decodeCNF, ← List.map_flatten, List.map_map]
  rfl

/-- The variable list names every variable of the decoded formula — the one
hypothesis the abstract correctness theorems make about it. -/
theorem mem_vsOf (x : SatTy.denote) :
    ∀ c ∈ decodeCNF x, ∀ l : Literal ℕ, l ∈ c → l.var ∈ vsOf x := by
  intro c hc l hl
  have hc' : c ∈ x.map (List.map litOf) := hc
  obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hc'
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hl
  exact List.mem_dedup.mpr
    (List.mem_map.mpr ⟨p, List.mem_flatten.mpr ⟨d, hd, hp⟩, rfl⟩)

/-- Keep-or-drop against a wanted label in the environment: an enumerated
variable `(u, k)` contributes its position `k` when `u` is the wanted label. -/
def keepEq : Code (.pair .nat (.pair .nat .nat)) (.list .nat) :=
  .branch (.comp (.pair (.comp .snd .fst) .fst) .natEq)
    (.comp (.comp .snd .snd) .listSingle) (.const (.list .nat) [])

/-- The positions of a label in the variable list, in order. -/
def matchIdxs : Code (.pair (.list .nat) .nat) (.list .nat) :=
  .comp (.pair .snd (.comp .fst .listEnum)) (.comp (.listMapEnv keepEq) .listJoin)

/-- The slot of a variable label: its first position in the variable list, or
the dummy slot `n` when it does not occur there. -/
def slotOfCode : Code (.pair (.list .nat) .nat) .nat :=
  .comp
    (.pair
      (.comp (.pair matchIdxs (.comp (.comp .fst .listLen) .listSingle)) .listAppend)
      (.const .nat 0))
    (.comp Code.listNth .listSum)

theorem matchIdxs_eval (l : List ℕ) (v : ℕ) :
    matchIdxs.eval (l, v) = (l.zipIdx.filter fun q ↦ decide (q.1 = v)).map Prod.snd := by
  have h : matchIdxs.eval (l, v) =
      (l.zipIdx.map fun q ↦ if decide (q.1 = v) = true then [q.2] else []).flatten := rfl
  rw [h, flatten_map_ite_eq_map_filter]

/-- The head of the position list: the first occurrence of the label, or
nothing when it is absent. -/
theorem matchIdxs_head (l : List ℕ) (v : ℕ) : ∀ s : ℕ,
    (((l.zipIdx s).filter fun q ↦ decide (q.1 = v)).map Prod.snd)[0]?
      = if v ∈ l then some (s + l.idxOf v) else none := by
  induction l with
  | nil => intro s; simp
  | cons a t ih =>
    intro s
    rw [List.zipIdx_cons, List.filter_cons]
    by_cases ha : a = v
    · subst ha
      rw [if_pos (by simp), List.map_cons, List.getElem?_cons_zero,
        if_pos (List.mem_cons_self ..), List.idxOf_cons_self, Nat.add_zero]
    · rw [if_neg (by simp [ha]), ih (s + 1), List.idxOf_cons_ne _ ha]
      by_cases hv : v ∈ t
      · rw [if_pos hv, if_pos (List.mem_cons_of_mem _ hv)]
        exact congrArg some (by omega)
      · rw [if_neg hv, if_neg (by simp [hv, Ne.symm ha])]

/-- **The slot lookup is faithful**: the program computes `varSlot`, on the
nose and for every input — including labels absent from the list, which land on
the dummy slot exactly as `varSlot` prescribes. -/
theorem slotOfCode_eval (l : List ℕ) (v : ℕ) : slotOfCode.eval (l, v) = (varSlot l v).1 := by
  have hval : slotOfCode.eval (l, v) =
      (Code.listNth.eval (matchIdxs.eval (l, v) ++ [l.length], 0)).sum := rfl
  have hlen : 0 < (matchIdxs.eval (l, v) ++ [l.length]).length := by
    simp
  have hget : (matchIdxs.eval (l, v) ++ [l.length])[0]? = some (varSlot l v).1 := by
    have hhead := matchIdxs_head l v 0
    rw [← matchIdxs_eval] at hhead
    have hslot : (varSlot l v).1 = min (l.idxOf v) l.length := rfl
    by_cases hv : v ∈ l
    · rw [if_pos hv, Nat.zero_add] at hhead
      obtain ⟨a, t, hat⟩ : ∃ a t, matchIdxs.eval (l, v) = a :: t := by
        match hm : matchIdxs.eval (l, v) with
        | [] => rw [hm] at hhead; simp at hhead
        | a :: t => exact ⟨a, t, rfl⟩
      rw [hat] at hhead ⊢
      rw [List.getElem?_cons_zero] at hhead
      rw [List.cons_append, List.getElem?_cons_zero, hslot,
        Nat.min_eq_left (List.idxOf_lt_length_of_mem hv).le]
      exact hhead
    · rw [if_neg hv] at hhead
      have hnil : matchIdxs.eval (l, v) = [] := by
        match hm : matchIdxs.eval (l, v) with
        | [] => rfl
        | a :: t => rw [hm, List.getElem?_cons_zero] at hhead; exact absurd hhead (by simp)
      rw [hnil, List.nil_append, List.getElem?_cons_zero, hslot,
        List.idxOf_of_notMem hv, Nat.min_self]
  rw [hval, listNth_eval hlen, List.sum_singleton]
  exact Option.some_inj.mp ((List.getElem?_eq_getElem hlen).symm.trans hget)

namespace Concrete

/-- SAT on concrete instances. -/
def SAT : Problem SatTy.denote := Lax833301Proofs.PackingReductions.SAT.comap decodeSat

theorem sat_iff (x : SatTy.denote) : SAT x ↔ (decodeCNF x).Satisfiable := Iff.rfl

end Concrete

end Cert
end Lax833301Proofs.PackingReductions
