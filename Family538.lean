import Slots538
namespace Family538
open FixedHeld447 Defect464 PeriodTable464 CropTable465 Literal470 Fast535
set_option maxHeartbeats 2200000
set_option maxRecDepth 16000

def w (g r : ℕ) : Prog := .seq (j g r) (x g)
def ep (g : ℕ) : Prog := .lit (List.replicate (3*g-2) 0)
def lp (g r : ℕ) : Prog := .seq (.rep (ee g) (r-3)) (lead g (g*(2*g+1)-g-3) 0)
def er (g r : ℕ) : List Nat :=
  [2] ++ repeated (longWord (3*g)) (g*(2*g+1)-3) ++ shortWord (3*g) ++
    B g ++ repeated (E g) (r-3) ++ X g
def lt (g : ℕ) : List Nat :=
  List.replicate (3*g-3) 0 ++ [2] ++ repeated (longWord (3*g)) g ++
    shortWord (3*g) ++ B g ++ X g

theorem rw_eq (g r : ℕ) : raw (w g r)=gapWord g r (X g) := by simp [w,raw,raw_x,raw_j,gapWord]

theorem esplit (g r : ℕ) (hg : 4≤g) (hr : 3≤r) :
    raw (ep g) ++ er g r = raw (w g r) := by
  have hP : 3≤g*(2*g+1) := le_trans (by omega : 3≤g) (Nat.le_mul_of_pos_right _ (by omega))
  rw [rw_eq]
  have he : E g = (longWord (3*g) ++ repeated (longWord (3*g)) (g*(2*g+1)-3)) ++
      shortWord (3*g) ++ B g := by
    unfold E A
    rw [←repeated_succ,show g*(2*g+1)-3+1=g*(2*g+1)-2 by omega]
  calc
    raw (ep g) ++ er g r = (E g ++ repeated (E g) (r-3)) ++ X g := by
      simp only [ep,raw,er,he,longWord,List.append_assoc]
    _ = _ := by rw [←repeated_succ,show r-3+1=r-2 by omega]; rfl

theorem lsplit (g r : ℕ) (hg : 4≤g) (hr : 3≤r) :
    raw (lp g r) ++ 0::lt g = raw (w g r) := by
  have hP : g+3≤g*(2*g+1) := by
    have := Nat.mul_le_mul_left g (show 2≤2*g+1 by omega)
    omega
  rw [rw_eq]
  simp only [lp,lead,raw,raw_ee,long,List.replicate_zero,List.append_nil,gapWord]
  have hz : 0::List.replicate (3*g-3) 0 = List.replicate (3*g-2) 0 := by
    rw [show 3*g-2=(3*g-3)+1 by omega,List.replicate_succ]
  have hrem : 0::lt g =
      (longWord (3*g) ++ repeated (longWord (3*g)) g) ++ shortWord (3*g) ++ B g ++ X g := by
    unfold lt longWord
    simp only [List.append_assoc]
    rw [show 3*g-2=(3*g-3)+1 by omega,List.replicate_succ]
    rfl
  -- Reassemble the long runs of the last complete pair.
  clear hz
  have hL : repeated (longWord (3*g)) (g*(2*g+1)-g-3) ++
      (longWord (3*g) ++ repeated (longWord (3*g)) g) =
      repeated (longWord (3*g)) (g*(2*g+1)-2) := by
    rw [←repeated_succ,←repeat_add,show g*(2*g+1)-g-3+(g+1)=g*(2*g+1)-2 by omega]
  have h : (repeated (E g) (r-3) ++ repeated (longWord (3*g)) (g*(2*g+1)-g-3)) ++
      ((longWord (3*g) ++ repeated (longWord (3*g)) g) ++ shortWord (3*g) ++ B g ++ X g) =
      (repeated (E g) (r-3) ++ E g) ++ X g := by
    conv_rhs => arg 1; arg 2; unfold E A
    rw [←hL]
    simp only [List.append_assoc]
  rw [hrem,h]
  have he := repeat_add (E g) (r-3) 1
  rw [show r-3+1=r-2 by omega,show repeated (E g) 1=E g by simp [repeated]] at he
  rw [←he]

def Hit (g r : ℕ) : Prop :=
  (run (ep g) (List.range (3*g+1))).rotate 1 =
    (run (.seq (.rep (w g r) (2*g-3)) (lp g r)) (List.range (3*g+1))).rotate (3*g)

theorem no_run (g r : ℕ) (hg : 4≤g) (hr : 3≤r) (hit : Hit g r)
    {α : Type} {p : List α} {ds : List Nat} (hp : p.length=3*g+1) (hn : NoRepeat p ds) :
    ¬ repeated (gapWord g r (X g)) (2*g-2) <:+: ds := by
  rw [←rw_eq,show 2*g-2=(2*g-4)+2 by omega]
  apply Slots538.reject_pure (w g r) (ep g) (lp g r) (2*g-4) (3*g+1)
    1 (3*g) 2 0 (er g r) (lt g) (lsplit g r hg hr) (esplit g r hg hr)
    (by simp [er,List.append_assoc]) (by omega) (by omega) _ hp hn
  simpa only [Hit,show 2*g-4+1=2*g-3 by omega] using hit

#print axioms no_run
end Family538
