import Chain472
import Partition467
namespace Spine473
open PeriodTable464 Defect464
set_option maxHeartbeats 2000000

inductive Cell (α : Type) where
  | max
  | defect (a : α)

-- A leading maximal stretch followed by (defect, length of following maximal stretch).
def split {α : Type} : List (Cell α) → Nat × List (α × Nat)
  | [] => (0,[])
  | .max::xs => let x := split xs; (x.1+1,x.2)
  | .defect z::xs => let x := split xs; (0,(z,x.1)::x.2)

def reconstruct {α : Type} (s : Nat × List (α × Nat)) : List (Cell α) :=
  List.replicate s.1 .max ++ s.2.flatMap (fun (z,c) => .defect z :: List.replicate c .max)

theorem rebuild {α : Type} (xs : List (Cell α)) : reconstruct (split xs) = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases x with
    | max =>
      simpa [split,reconstruct,List.replicate_succ] using congrArg (List.cons .max) ih
    | defect z =>
      simpa [split,reconstruct,List.flatMap_cons,List.append_assoc] using congrArg (List.cons (.defect z)) ih

def render {α : Type} (g : Nat) (code : α → List Nat) (xs : List (Cell α)) :=
  xs.flatMap fun x => match x with
    | .max => E g
    | .defect z => code z

def atom {α : Type} (g : Nat) (code : α → List Nat) (x : α × Nat) :=
  code x.1 ++ repeated (E g) x.2

def materialize {α : Type} (g : Nat) (code : α → List Nat) (xs : List (α × Nat)) :=
  xs.flatMap (atom g code)

theorem rep_render {α : Type} (g : Nat) (code : α → List Nat) (n : Nat) :
    render g code (List.replicate n .max) = repeated (E g) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ,repeated_succ]
    change E g ++ render g code (List.replicate n .max) = _
    rw [ih]

theorem write_split {α : Type} (g : Nat) (code : α → List Nat) (xs : List (Cell α)) :
    render g code xs = repeated (E g) (split xs).1 ++ materialize g code (split xs).2 := by
  conv_lhs => rw [← rebuild xs]
  simp only [reconstruct,render,List.flatMap_append]
  rw [show List.flatMap (fun x => match x with | Cell.max => E g | Cell.defect z => code z)
          (List.replicate (split xs).1 Cell.max) = repeated (E g) (split xs).1 from rep_render g code _]
  congr 1
  generalize (split xs).2 = ys
  induction ys with
  | nil => rfl
  | cons y ys ih =>
    simp only [List.flatMap_cons,List.flatMap_append]
    rw [ih]
    change code y.1 ++ render g code (List.replicate y.2 .max) ++ materialize g code ys = _
    rw [rep_render]
    simp [materialize,atom,List.append_assoc]

def spacings {α : Type} (xs : List (α × Nat)) := xs.dropLast.map (·.2 + 1)

theorem spacing_count {α : Type} (xs : List (α × Nat)) :
    (spacings xs).length = xs.length-1 := by simp [spacings]

theorem cover_len {α : Type} (xs : List (Cell α)) :
    xs.length = (split xs).1 + ((split xs).2.map (·.2 + 1)).sum := by
  conv_lhs => rw [← rebuild xs]
  simp only [reconstruct,List.length_append,List.length_replicate]
  congr 1
  generalize (split xs).2 = ys
  induction ys with
  | nil => rfl
  | cons z zs ih =>
    simp only [List.flatMap_cons,List.length_append,List.length_cons,List.length_replicate,
      List.map_cons,List.sum_cons]
    rw [ih]

theorem suffix_context {α : Type} (g : Nat) (code : α → List Nat)
    (a b c : List (α × Nat)) (lead : Nat)
    (h : ∀ z, ∃ tail, code z = 0::tail) :
    (materialize g code b ++ [0]) <:+:
    (repeated (E g) lead ++ materialize g code (a++b++c) ++ [0]) := by
  have hc : ∃ tail, materialize g code c ++ [0] = 0::tail := by
    cases c with
    | nil => exact ⟨[],rfl⟩
    | cons x cs =>
      obtain ⟨tail,ht⟩ := h x.1
      simp [materialize,atom,ht,List.append_assoc,List.cons_append]
  obtain ⟨tail,ht⟩ := hc
  refine ⟨repeated (E g) lead ++ materialize g code a,tail,?_⟩
  simp [materialize,List.flatMap_append,List.append_assoc] at ht ⊢
  rw [ht]
 
#print axioms rebuild
#print axioms write_split
#print axioms cover_len
#print axioms suffix_context

-- One last formal group may contain the phantom short after the terminal
-- actual gap. Do not use this group for any comparison or period witness.
-- Its loss is nonnegative so restoring it costs only one group in the ledger.
theorem restore_last (A T complete dFull dComplete B N : Int)
    (hA : 0 ≤ A) (hT : 0 ≤ T) (hd : dComplete ≤ dFull)
    (hn : N ≤ complete+1) (hb : A*complete ≤ T*dComplete+B) :
    A*N ≤ T*dFull+B+A := by
  have h1 := mul_le_mul_of_nonneg_left hn hA
  have h2 := mul_le_mul_of_nonneg_left hd hT
  nlinarith

-- Re-check both v466 departure tolls with the extra A in the group budget.
def withPhantom (g A R : Int) (overfull : Bool) : Int :=
  let c := 2*(A*R-1)
  Endpoint466.total g A R overfull + 2*c*A

theorem restart17_with_phantom :
    withPhantom 5 79 29 false < 0 ∧ withPhantom 5 79 29 true < 0 := by decide +kernel

theorem restart20_with_phantom :
    withPhantom 6 105 18 false < 0 ∧ withPhantom 6 105 18 true < 0 := by decide +kernel

#print axioms restore_last
#print axioms restart17_with_phantom
#print axioms restart20_with_phantom
end Spine473
