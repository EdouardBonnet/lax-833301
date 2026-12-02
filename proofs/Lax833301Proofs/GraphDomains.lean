import Lax833301Proofs.Enumeration
import Lax833301Proofs.ExpandedBags

namespace Lax833301Proofs.GraphDomains

open Lax833301 Lax833301.ThreePartition Lax833301.Tracks Lax833301.Schedules Lax833301.Expansion Lax833301.Realization
open Lax434930.PolynomialTime Lax323828Proofs.PCPFoundation.Complexity WordTables TableScan Enumeration

variable {X : Type} {key : X → Word} {u : X → Instance}

private def fields (I : Instance) := List.ofFn fun i => numeral (I.size i)

private theorem input_form (I : Instance) : I.bits = numeral I.m ++ (numeral I.b ++ (fields I).flatten) :=
  List.append_assoc ..

theorem bins (src : Writes key (fun x => (u x).bits)) : Reads key (fun x => (u x).m) :=
  readNumeral (word_congr src fun x => input_form (u x))

theorem bound (src : Writes key (fun x => (u x).bits)) : Reads key (fun x => (u x).b) :=
  readNumeral (numeralTail (word_congr src fun x => input_form (u x)))

theorem itemCount (src : Writes key (fun x => (u x).bits)) : Reads key (fun x => items (u x)) :=
  (Reads.const 3).mul (bins src)

theorem nameLen (src : Writes key (fun x => (u x).bits)) : Reads key (fun x => nameLength (u x)) := by
  obtain ⟨f,hf,e⟩ := itemCount src
  exact ⟨_,(UnaryFn.const 2).clog hf,fun x => by simp only [e,nameLength]⟩

theorem stageCount (src : Writes key (fun x => (u x).bits)) : Reads key (fun x => stages (u x)) :=
  (itemCount src).mul (nameLen src)

theorem slotCount (src : Writes key (fun x => (u x).bits)) : Reads key (fun x => slots (u x)) :=
  ((Reads.const 2).mul (bins src)).mul (bound src)

private lemma field_eq (I : Instance) (i : Fin (fields I).length) :
    (fields I)[i] = numeral (I.size ⟨i.val,by simpa [fields] using i.isLt⟩) := by
  change (List.ofFn _)[i.val] = _; rw [List.getElem_ofFn]

theorem itemValue (src : Writes key (fun x => (u x).bits)) {i : (x : X) → Fin (items (u x))}
    (hi : Reads key (fun x => (i x).val)) : Reads key (fun x => (u x).size (i x)) := by
  have arr : Writes key (fun x => (fields (u x)).flatten ++ []) := by
    simpa only [List.append_nil] using numeralTail (numeralTail (word_congr src (fun x => input_form (u x))))
  have off : Reads key (fun x => before (fields (u x)) (i x).val) := by
    apply array_offset arr hi (fun x => by simpa only [fields,List.length_ofFn] using (i x).isLt.le)
    intro Y w orig j rest _ rem
    simp only [field_eq] at rem ⊢
    simpa [numeral,Lax429075.Encoding.encodeNat] using (readNumeral rem).add (Reads.const 1)
  have tail := array_suffix arr off
  apply readNumeral (tail := fun x => ((fields (u x)).drop ((i x).val+1)).flatten)
  apply word_congr tail
  intro x
  have hi' : (i x).val < (fields (u x)).length := by simpa [fields] using (i x).isLt
  rw [List.drop_eq_getElem_cons hi',List.flatten_cons,List.append_nil]
  congr 1; exact field_eq _ ⟨_,hi'⟩

theorem totalItemValue (src : Writes key (fun x => (u x).bits)) {i : X → ℕ}
    (hi : Reads key i) : Reads key (fun x => itemSize (u x) (i x)) := by
  apply chooseOn (hi.lt (itemCount src))
  · apply num_congr (itemValue (u := fun z : {x // i x < items (u x)} => u z.val) (restrictWord (u := Subtype.val) src)
      (i := fun z => ⟨i z.val,z.property⟩) (restrictNum (u := Subtype.val) hi))
    intro z; simp [itemSize,z.property]
  · apply num_congr (Reads.const 0); intro z; simp [itemSize,z.property]

theorem testBit {a j : X → ℕ} (ha : Reads key a) (hj : Reads key j) :
    Tests key (fun x => (a x).testBit (j x) = true) := by
  obtain ⟨f,hf,ef⟩ := ha
  obtain ⟨g,hg,eg⟩ := hj
  have cap := (UnaryFn.const 2).powMin hg (hf.add (UnaryFn.const 1))
  refine ⟨_,FPPred.eq ((hf.div cap).mod (UnaryFn.const 2)) (UnaryFn.const 1),fun x => ?_⟩
  simp only [Nat.testBit_eq_decide_div_mod_eq,decide_eq_true_eq,ef,eg]
  by_cases small : 2^j x ≤ a x+1
  · rw [min_eq_left small]
  · rw [min_eq_right (by omega),Nat.div_eq_of_lt (by omega : a x < a x+1),Nat.div_eq_of_lt (by omega : a x < 2^j x)]

abbrev Dom := Family Instance.bits

def item : Dom (fun I => Fin (items I)) := finite _ (itemCount (Writes.input _))
def name : Dom (fun I => Fin (nameLength I)) := finite _ (nameLen (Writes.input _))
def stage : Dom (fun I => Fin (stages I)) := finite _ (stageCount (Writes.input _))
def slot : Dom (fun I => Fin (slots I)) := finite _ (slotCount (Writes.input _))
def boundary : Dom (fun I => Fin (items I+1)) := finite _ ((itemCount (Writes.input _)).add (Reads.const 1))
def nameRow : Dom (fun I => Fin (stages I+1)) := finite _ ((stageCount (Writes.input _)).add (Reads.const 1))
def smallFin (n : ℕ) : Dom (fun _ => Fin n) := finite _ (Reads.const n)

def letters : Dom (fun I => (i : Fin (items I)) × Fin (2*I.size i)) :=
  sigma item (finite _ ((Reads.const 2).mul (itemValue (u := Sigma.fst) (fstW (Writes.input _))
    (i := Sigma.snd) (by simpa only [item,finite,List.length_replicate] using (sndW (a := fun z : Sigma (fun I => Fin (items I)) => z.1.bits)
      (b := fun z => List.replicate z.2.val true) (Writes.input _)).length))))

/- Use the bit itself as the code of a Boolean. The enumeration supplies both rows. -/
def flags : Dom (fun _ => Bool) where
  code _ a := [a]
  injective _ _ _ e := by simpa using e
  elems _ := [false,true]
  nodup _ := by decide
  complete _ a := by cases a <;> decide
  emit := by
    intro X k u row src body
    have single (v : Bool) := words_comp (u := fun x : X => ⟨x,v⟩) body (pairW (Writes.input k) (Writes.const [v]))
    exact word_congr ((single false).append (single true)) (fun x => by simp)

def blockers : Dom Blocker := sum item (sum (prod nameRow (smallFin 4)) slot)
def fixed : Dom Fixed := sum (smallFin 4) (sum (prod stage flags) (prod blockers flags))
def probes : Dom Probe := sum boundary (sum (prod item name) letters)
def hostEvents : Dom (fun I => (template I).Event) := sum fixed probes

def events : (d : ℕ) → Dom (fun I => Event (template I) d)
  | 0 => flags
  | d+1 => sum fixed (prod probes (events d))

noncomputable def intervals : (d : ℕ) → Dom (fun I => Interval (template I) d)
  | 0 => constFamily _ Unit
  | d+1 => sum blockers (prod probes (intervals d))

noncomputable def nodes (d : ℕ) : Dom (fun I => Node (template I) d) := sum (events d) (intervals d)
noncomputable def coords : (d : ℕ) → Dom (fun _ => Coord d)
  | 0 => constFamily _ Unit
  | d+1 => prod (smallFin 7) (coords d)
noncomputable def words (t : ℕ) : Dom (fun _ => Bits t) where
  code _ x := List.ofFn x
  injective _ := List.ofFn_injective
  elems _ := List.ofFn (Fintype.equivFin (Bits t)).symm
  nodup _ := List.nodup_ofFn.mpr (Fintype.equivFin (Bits t)).symm.injective
  complete _ a := List.mem_ofFn.mpr ⟨(Fintype.equivFin (Bits t)) a,(Fintype.equivFin (Bits t)).symm_apply_apply _⟩
  emit := by
    intro X k u row src body
    suffices WriteList : ∀ vs : List (Bits t), Writes k (fun x => vs.flatMap (row x)) by
      exact WriteList _
    intro vs
    induction vs with
    | nil => exact Writes.const []
    | cons v tail ih =>
      apply Writes.append _ ih
      apply words_comp (u := fun x : X => ⟨x,v⟩) body
      exact pairW (Writes.input k) (Writes.const (List.ofFn v))
def groups (t : ℕ) : Dom (fun _ => Group t) := prod (smallFin t) (smallFin t)

noncomputable def vertices (d t : ℕ) : Dom (fun I => Vertex (template I) d t) :=
  sum (prod (nodes d) (prod (smallFin t) (words t)))
    (sum (prod (coords d) (smallFin t)) (prod (intervals d) (prod (groups t) (words t))))

end Lax833301Proofs.GraphDomains
