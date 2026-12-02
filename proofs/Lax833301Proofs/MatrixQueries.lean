import Lax833301Proofs.GraphDomains

namespace Lax833301Proofs.MatrixQueries

open Lax434930.PolynomialTime Lax323828Proofs.PCPFoundation.Complexity
open Lax833301.ThreePartition Lax833301.Tracks WordTables TableScan Enumeration GraphDomains

variable {X : Type} {k : X → Word}

/-- Each expression carries a single polynomial-time program for all its inputs. -/
structure Text (k : X → Word) where
  val : X → Word
  writes : Writes k val

structure Number (k : X → Word) where
  val : X → ℕ
  reads : Reads k val

structure Test (k : X → Word) where
  val : X → Prop
  tests : Tests k val

instance (n : ℕ) : OfNat (Number k) n := ⟨⟨fun _ => n,Reads.const n⟩⟩
instance : Add (Number k) := ⟨fun a b => ⟨_,a.reads.add b.reads⟩⟩
instance : Sub (Number k) := ⟨fun a b => ⟨_,a.reads.sub b.reads⟩⟩
instance : Mul (Number k) := ⟨fun a b => ⟨_,a.reads.mul b.reads⟩⟩
instance : Div (Number k) := ⟨fun a b => ⟨_,a.reads.div b.reads⟩⟩
instance : Mod (Number k) := ⟨fun a b => ⟨_,a.reads.mod b.reads⟩⟩

def Text.literal (s : Word) : Text k := ⟨_,Writes.const s⟩
def Text.length (s : Text k) : Number k := ⟨_,s.writes.length⟩
def Text.pair (s t : Text k) : Text k := ⟨_,pairW s.writes t.writes⟩
def Text.left (s : Text k) : Text k where
  val x := pairFst (s.val x)
  writes := by
    obtain ⟨f,h,e⟩ := s.writes
    exact ⟨_,mem_FP_comp h pairFst_mem_FP,fun x => congrArg pairFst (e x)⟩
def Text.right (s : Text k) : Text k where
  val x := pairSnd (s.val x)
  writes := by
    obtain ⟨f,h,e⟩ := s.writes
    exact ⟨_,mem_FP_comp h pairSnd_mem_FP,fun x => congrArg pairSnd (e x)⟩
def Text.same (s t : Text k) : Test k := ⟨_,wordEq s.writes t.writes⟩
def Text.flag (s : Text k) : Test k := s.same (.literal [true])
def Text.secondTag (s : Text k) : Test k := s.left.flag
def Text.bit (s : Text k) (i : Number k) : Test k := ⟨_,s.writes.bit i.reads⟩
def Text.inl (s : Text k) : Text k := (Text.literal [false]).pair s
def Text.inr (s : Text k) : Text k := (Text.literal [true]).pair s

def Number.same (a b : Number k) : Test k := ⟨_,a.reads.eq b.reads⟩
def Number.lt (a b : Number k) : Test k := ⟨_,a.reads.lt b.reads⟩
def Test.both (p q : Test k) : Test k := ⟨_,p.tests.and q.tests⟩
def Test.either (p q : Test k) : Test k := ⟨_,p.tests.or q.tests⟩
def Test.neg (p : Test k) : Test k where
  val x := ¬p.val x
  tests := by
    obtain ⟨q,h,e⟩ := p.tests
    exact ⟨_,h.not,fun x => not_congr (e x)⟩
def Number.le (a b : Number k) := (b.lt a).neg
noncomputable def Test.number (p : Test k) (a b : Number k) : Number k := by
  classical exact ⟨_,p.tests.choose a.reads b.reads⟩
noncomputable def Test.text (p : Test k) (a b : Text k) : Text k := by
  classical exact ⟨_,conditionalW p.tests a.writes b.writes⟩
noncomputable def Test.select (p a b : Test k) : Test k := by
  classical exact ⟨_,p.tests.branch a.tests b.tests⟩
noncomputable def Number.max (a b : Number k) := (a.lt b).number b a

/- Evaluation rules avoid exposing any details of the machine witnesses. -/
@[simp] theorem number_val (n : ℕ) (x : X) : (OfNat.ofNat n : Number k).val x = n := rfl
@[simp] theorem add_val (a b : Number k) (x : X) : (a+b).val x = a.val x+b.val x := rfl
@[simp] theorem sub_val (a b : Number k) (x : X) : (a-b).val x = a.val x-b.val x := rfl
@[simp] theorem mul_val (a b : Number k) (x : X) : (a*b).val x = a.val x*b.val x := rfl
@[simp] theorem div_val (a b : Number k) (x : X) : (a/b).val x = a.val x/b.val x := rfl
@[simp] theorem mod_val (a b : Number k) (x : X) : (a%b).val x = a.val x%b.val x := rfl
@[simp] theorem lit_val (s : Word) (x : X) : (Text.literal s : Text k).val x = s := rfl
@[simp] theorem length_val (s : Text k) (x : X) : s.length.val x = (s.val x).length := rfl
@[simp] theorem pair_val (s t : Text k) (x : X) : (s.pair t).val x = pair (s.val x) (t.val x) := rfl
@[simp] theorem left_val (s : Text k) (x : X) : s.left.val x = pairFst (s.val x) := rfl
@[simp] theorem right_val (s : Text k) (x : X) : s.right.val x = pairSnd (s.val x) := rfl
@[simp] theorem flag_val (s : Text k) (x : X) : s.flag.val x ↔ s.val x = [true] := Iff.rfl
@[simp] theorem tag_val (s : Text k) (x : X) : s.secondTag.val x ↔ pairFst (s.val x) = [true] := Iff.rfl
@[simp] theorem bit_val (s : Text k) (i : Number k) (x : X) : (s.bit i).val x ↔ bitOf (s.val x) (i.val x) = true := Iff.rfl
@[simp] theorem texteq_val (s t : Text k) (x : X) : (s.same t).val x ↔ s.val x = t.val x := Iff.rfl
@[simp] theorem inl_val (s : Text k) (x : X) : s.inl.val x = pair [false] (s.val x) := rfl
@[simp] theorem inr_val (s : Text k) (x : X) : s.inr.val x = pair [true] (s.val x) := rfl
@[simp] theorem same_val (a b : Number k) (x : X) : (a.same b).val x ↔ a.val x=b.val x := Iff.rfl
@[simp] theorem lt_val (a b : Number k) (x : X) : (a.lt b).val x ↔ a.val x<b.val x := Iff.rfl
@[simp] theorem le_val (a b : Number k) (x : X) : (a.le b).val x ↔ a.val x≤b.val x := not_lt
@[simp] theorem both_val (p q : Test k) (x : X) : (p.both q).val x ↔ p.val x ∧ q.val x := Iff.rfl
@[simp] theorem either_val (p q : Test k) (x : X) : (p.either q).val x ↔ p.val x ∨ q.val x := Iff.rfl
@[simp] theorem neg_val (p : Test k) (x : X) : p.neg.val x ↔ ¬p.val x := Iff.rfl
@[simp] theorem branchN_val (p : Test k) (a b : Number k) (x : X) [Decidable (p.val x)] :
    (p.number a b).val x = if p.val x then a.val x else b.val x := by by_cases h : p.val x <;> simp [Test.number,h]
@[simp] theorem branchW_val (p : Test k) (a b : Text k) (x : X) [Decidable (p.val x)] :
    (p.text a b).val x = if p.val x then a.val x else b.val x := by by_cases h : p.val x <;> simp [Test.text,h]
@[simp] theorem select_val (p a b : Test k) (x : X) [Decidable (p.val x)] :
    (p.select a b).val x ↔ if p.val x then a.val x else b.val x := by by_cases h : p.val x <;> simp [Test.select,h]
@[simp] theorem max_val (a b : Number k) (x : X) : (a.max b).val x = max (a.val x) (b.val x) := by
  classical simp [Number.max]; split <;> omega

structure Source (k : X → Word) where
  instanceAt : X → Instance
  input : Writes k (fun x => (instanceAt x).bits)

def Source.m (S : Source k) : Number k := ⟨_,bins S.input⟩
def Source.b (S : Source k) : Number k := ⟨_,bound S.input⟩
def Source.n (S : Source k) : Number k := ⟨_,itemCount S.input⟩
def Source.h (S : Source k) : Number k := ⟨_,nameLen S.input⟩
def Source.stages (S : Source k) : Number k := ⟨_,stageCount S.input⟩
def Source.slots (S : Source k) : Number k := ⟨_,slotCount S.input⟩
def Source.size (S : Source k) (i : Number k) : Number k := ⟨_,totalItemValue S.input i.reads⟩
def Number.testBit (a b : Number k) : Test k := ⟨_,GraphDomains.testBit a.reads b.reads⟩

end Lax833301Proofs.MatrixQueries
