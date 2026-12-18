import Slots538
namespace Pure23538
open FixedHeld447 Defect464 PeriodTable464 CropTable465 Literal470 Fast535
set_option maxRecDepth 25000
set_option maxHeartbeats 6000000

def ww : Prog := .seq (j 7 85) (x 7)
def ee0 : Prog := .seq (.rep (ee 7) 23) (.seq (aa 7) (lead 7 4 19))
def ll0 : Prog := .seq (.rep (ee 7) 58) (lead 7 103 0)
def erest : List Nat := [2] ++ shortWord 21 ++ repeated (E 7) 59 ++ X 7
def ltail : List Nat := List.replicate 17 0 ++ [2] ++ B 7 ++ repeated (E 7) 24 ++ X 7

theorem raw_ww : raw ww = gapWord 7 85 (X 7) := by simp [ww,raw,raw_x,raw_j,gapWord]

theorem esplit : raw ee0 ++ erest = raw ww := by
  change (repeated (E 7) 23 ++ (A 7 ++ (repeated (longWord 21) 4 ++ List.replicate 19 0))) ++ _ = _
  rw [raw_ww]
  simp only [erest,List.append_assoc,gapWord]
  rw [←List.append_assoc (List.replicate 19 0) [2]]
  change repeated (E 7) 23 ++ (A 7 ++ (repeated (longWord 21) 4 ++
    (longWord 21 ++ (shortWord 21 ++ (repeated (E 7) 59 ++ X 7))))) = _
  have hL : repeated (longWord 21) 4 ++ longWord 21 = repeated (longWord 21) 5 := by
    simpa only [show repeated (longWord 21) 1=longWord 21 by simp [repeated]] using
      (repeat_add (longWord 21) 4 1).symm
  rw [←List.append_assoc (repeated (longWord 21) 4) (longWord 21),hL]
  have h : repeated (E 7) 23 ++ (A 7 ++ (repeated (longWord 21) 5 ++
      (shortWord 21 ++ (repeated (E 7) 59 ++ X 7)))) =
      (repeated (E 7) 23 ++ (E 7 ++ repeated (E 7) 59)) ++ X 7 := by
    conv_rhs => arg 1; arg 2; arg 1; unfold E B
    simp only [List.append_assoc]
  rw [h,←repeated_succ,←repeat_add]

theorem lsplit : raw ll0 ++ 0::ltail = raw ww := by
  change (repeated (E 7) 58 ++ (repeated (longWord 21) 103 ++ [])) ++ _ = _
  rw [raw_ww]
  simp only [ltail,List.append_nil,List.append_assoc,gapWord]
  change repeated (E 7) 58 ++ (repeated (longWord 21) 103 ++
    (List.replicate 18 0 ++ ([2] ++ (B 7 ++ (repeated (E 7) 24 ++ X 7))))) = _
  rw [←List.append_assoc (List.replicate 18 0) [2]]
  have h : repeated (E 7) 58 ++ (repeated (longWord 21) 103 ++
      (shortWord 21 ++ (B 7 ++ (repeated (E 7) 24 ++ X 7)))) =
      (repeated (E 7) 58 ++ (E 7 ++ repeated (E 7) 24)) ++ X 7 := by
    conv_rhs => arg 1; arg 2; arg 1; unfold E A
    simp only [List.append_assoc]
  change repeated (E 7) 58 ++ (repeated (longWord 21) 103 ++
      (shortWord 21 ++ (B 7 ++ (repeated (E 7) 24 ++ X 7)))) = _
  rw [h,←repeated_succ,←repeat_add]

theorem hit : (run ee0 (List.range 22)).rotate 0 =
    (run (.seq (.rep ww 1) ll0) (List.range 22)).rotate 2 := by decide +kernel

theorem no_two {α : Type} {p : List α} {ds : List Nat}
    (hp : p.length=22) (hn : NoRepeat p ds) :
    ¬ repeated (gapWord 7 85 (X 7)) 2 <:+: ds := by
  rw [←raw_ww]
  exact Slots538.reject_pure ww ee0 ll0 0 22 0 2 2 0 erest ltail lsplit esplit rfl
    (by decide) (by decide) hit hp hn
#print axioms hit
#print axioms no_two
end Pure23538
