import Lax833301Proofs.PackingReductions.Sets.Matching3D.FromSat.Adequacy
import Lax833301Proofs.PackingMachine
import Lax833301Proofs.PackingInstances
import Lax429075.CircuitMachine
import Lax429075.TseitinCorrect
import Lax434930Proofs.PolynomialComposition

namespace Lax833301Proofs.ThreePartition

open Lax434930.PolynomialTime Lax434930.NondeterministicPolynomialTime
open Lax833301.Instances Lax833301.ThreePartition Lax429075.Encoding
open PackingReductions PackingReductions.Cert WordTables TableScan Enumeration ListReader

private def satData (F : Lax429075.CNF.Formula) : SatTy.denote :=
  F.map fun c => c.map fun l => (l.index,l.positive)

private lemma list_map_encode {α β : Type} (g : β → Word) (f : α → β) (l : List α) :
    encodeList g (l.map f) = encodeList (g ∘ f) l := by
  induction l with | nil => rfl | cons a l ih => simp [encodeList,ih,Function.comp_def]

private lemma clause_code (C : Lax429075.CNF.Clause) :
    PackingMachine.encode ClauseTy (C.map (fun l => (l.index,l.positive))) = encodeClause C := by
  change encodeList _ (C.map _) = _
  rw [list_map_encode]; rfl

private lemma formula_code (F : Lax429075.CNF.Formula) :
    PackingMachine.encode SatTy (satData F) = encodeCNF F := by
  change encodeList _ (F.map _) = _
  rw [list_map_encode]
  exact congrArg (fun c => encodeList c F) (funext clause_code)

private lemma formula_correct (F : Lax429075.CNF.Formula) :
    Concrete.SAT (satData F) ↔ Lax429075.CNF.Satisfiable F := by
  rw [Concrete.sat_iff]
  change (∃ σ : ℕ → Bool, ∀ c ∈ Cert.decodeCNF (satData F), ∃ l ∈ c, σ l.var = l.polarity) ↔ _
  unfold Lax429075.CNF.Satisfiable Lax429075.CNF.eval
  apply exists_congr; intro σ
  simp only [Cert.decodeCNF,satData,List.map_map,List.forall_mem_map,
    Function.comp_apply,List.all_eq_true,List.any_eq_true]
  apply forall_congr'; intro c
  apply forall_congr'; intro _
  have literal (l : Lax429075.CNF.Literal) :
      σ l.index = l.positive ↔ l.eval σ = true := by
    cases l with
    | mk i b => cases b <;> cases h : σ i <;> simp [Lax429075.CNF.Literal.eval,h]
  constructor
  · rintro ⟨_,hm,ok⟩
    obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hm
    exact ⟨l,hl,(literal l).mp ok⟩
  · rintro ⟨l,hl,ok⟩
    exact ⟨_,List.mem_map_of_mem hl,(literal l).mpr ok⟩

private def chain := satToMatching3DCertified.comp matching3DToThreePartitionCertified
private def result (f : SatTy.denote) := decodeNumberTargetUnary (chain.code.eval f)

private lemma window (f : SatTy.denote) : ThreePartitionWindow (result f) :=
  (fourPartitionToThreePartitionCode_spec (matching3DToFourPartitionCode.eval (satToMatching3DCode.eval f))).2

private lemma chain_correct (f : SatTy.denote) : THREE_PARTITION (result f) ↔ Concrete.SAT f := by
  have h := chain.correct f
  change Concrete.SAT f ↔ ThreePartitionWindow (result f) ∧ THREE_PARTITION (result f) at h
  exact ⟨fun yes => h.mpr ⟨window f,yes⟩,fun yes => (h.mp yes).2⟩

private theorem listCount {X : Type} {k : X → Word} (t : Ty) {l : X → List t.denote}
    (h : Writes k (fun x => PackingMachine.encode (.list t) (l x))) : Reads k (fun x => (l x).length) := by
  apply listLength (PackingMachine.sized t) (tail := fun _ => [])
  simpa only [PackingMachine.encode,List.append_nil] using h

private theorem normalized {X : Type} {k : X → Word} (v : X → NumberTargetUnaryTy.denote)
    (src : Writes k (fun x => PackingMachine.encode NumberTargetUnaryTy (v x)))
    (w : ∀ x, ThreePartitionWindow (decodeNumberTargetUnary (v x))) :
    Writes k (fun x => (PackingInstances.normalize _ (w x)).bits) := by
  have items := PackingMachine.fst (a := .list .unary) (b := .unary) (v := v) src
  have cap := PackingMachine.snd (a := .list .unary) (b := .unary) (v := v) src
  have n := listCount _ items
  have b := listCount _ cap
  have sizes := PackingMachine.eachValue (PackingMachine.sized .unary) items
    (fun _ a => numeral a.length) (fun orig a _ value => (listCount .bool value).numeral)
  have regular := (((n.div (Reads.const 3)).numeral.append b.numeral).append sizes)
  have middle := conditionalW ((n.mod (Reads.const 3)).eq (Reads.const 0)) regular (Writes.const PackingInstances.no.bits)
  apply word_congr (conditionalW (n.eq (Reads.const 0)) (Writes.const PackingInstances.yes.bits) middle)
  intro x
  rw [PackingInstances.normalize_bits]
  simp only [decodeNumberTargetUnary,List.length_map,List.map_map,Function.comp_def,List.flatMap,unaryVal,numeral]

/--
---
conclusion: Lax833301.ThreePartition.hardness
---
Cook–Levin supplies an encoded CNF formula on every input. Compose the
certified reductions from SAT to 3-dimensional matching, to unary
4-Partition, and to unary 3-Partition. The list programs for these
reductions compile to polynomial-time bit-string transducers. Relabel the
parts as bins and write the item sizes in unary.
-/
theorem hardness (A : Language) (hA : A ∈ NP) :
    ∃ f : Word → Word, Poly f ∧ ∀ x, ∃ I : Instance, f x = I.bits ∧ (x ∈ A ↔ I.Positive) := by
  have src := word_congr (Writes.input encodeCNF) (fun F => (formula_code F).symm)
  have machine := normalized (fun F => chain.code.eval (satData F))
    (PackingMachine.run chain.code src) (fun F => window (satData F))
  obtain ⟨g,hg,eg⟩ := machine.machine
  obtain ⟨V,hV,p,accept⟩ := hA
  obtain ⟨C,hC,sat⟩ := Lax429075.CircuitMachine.compile V hV p
  let form x := Lax429075.Tseitin.encode (C x)
  refine ⟨g ∘ (fun x => encodeCNF (form x)),Lax434930Proofs.PolynomialComposition.comp hC.some hg.some,fun x => ?_⟩
  refine ⟨PackingInstances.normalize _ (window (satData (form x))),eg (form x),?_⟩
  rw [PackingInstances.normalize_correct,chain_correct,formula_correct]
  exact (accept x).trans ((sat x).symm.trans (Lax429075.TseitinCorrect.correct (C x)).symm)

end Lax833301Proofs.ThreePartition
