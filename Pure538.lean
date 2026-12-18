import Fast535
namespace Pure538
open FixedHeld447 Defect464 PeriodTable464 CropTable465 Literal470 Fast535
set_option maxRecDepth 20000
set_option maxHeartbeats 3500000

def w : Prog := .seq (j 5 30) (x 5)
def early : Prog := .seq (.rep (ee 5) 19) (lead 5 26 0)
def latePart : Prog := .seq (.rep (ee 5) 7) (lead 5 36 10)
def late : Prog := .seq (.rep w 5) latePart

def earlyRest : List Nat :=
  repeated (longWord 15) 27 ++ shortWord 15 ++ B 5 ++ repeated (E 5) 8 ++ X 5
def lateTail : List Nat :=
  List.replicate 2 0 ++ [2] ++ repeated (longWord 15) 16 ++ shortWord 15 ++ B 5 ++
  repeated (E 5) 20 ++ X 5

theorem raw_w : raw w = gapWord 5 30 (X 5) := by simp [w,raw,raw_x,raw_j,gapWord]

theorem early_split : raw early ++ earlyRest = raw w := by
  change (repeated (E 5) 19 ++ (repeated (longWord 15) 26 ++ [])) ++ _ = _
  rw [raw_w]
  simp only [List.append_nil,earlyRest,List.append_assoc,gapWord]
  rw [←List.append_assoc (repeated (longWord 15) 26) (repeated (longWord 15) 27),←repeat_add]
  change repeated (E 5) 19 ++ (repeated (longWord 15) 53 ++ (shortWord 15 ++ (B 5 ++ (repeated (E 5) 8 ++ X 5)))) = _
  have hE : E 5 = repeated (longWord 15) 53 ++ (shortWord 15 ++ B 5) := by simp only [E,A,List.append_assoc]
  have h : repeated (E 5) 19 ++ (repeated (longWord 15) 53 ++
      (shortWord 15 ++ (B 5 ++ (repeated (E 5) 8 ++ X 5)))) =
      (repeated (E 5) 19 ++ (E 5 ++ repeated (E 5) 8)) ++ X 5 := by
    conv_rhs => arg 1; arg 2; arg 1; rw [hE]
    simp only [List.append_assoc]
  rw [h,←repeated_succ,←repeat_add]

theorem late_split : raw latePart ++ 0::lateTail = raw w := by
  rw [raw_w]
  change (repeated (E 5) 7 ++ (repeated (longWord 15) 36 ++ List.replicate 10 0)) ++
    (0::lateTail) = _
  simp only [lateTail,List.append_assoc,gapWord]
  change repeated (E 5) 7 ++ (repeated (longWord 15) 36 ++
    (List.replicate 10 0 ++ (List.replicate 3 0 ++ ([2] ++ (repeated (longWord 15) 16 ++ _))))) = _
  rw [←List.append_assoc (List.replicate 10 0),←List.replicate_add,
    ←List.append_assoc (List.replicate (10+3) 0) [2]]
  change repeated (E 5) 7 ++ (repeated (longWord 15) 36 ++
    (longWord 15 ++ (repeated (longWord 15) 16 ++ (shortWord 15 ++ (B 5 ++ (repeated (E 5) 20 ++ X 5)))))) = _
  rw [←List.append_assoc (longWord 15),←repeated_succ,←List.append_assoc (repeated (longWord 15) 36),←repeat_add]
  have hE : E 5 = repeated (longWord 15) 53 ++ (shortWord 15 ++ B 5) := by simp only [E,A,List.append_assoc]
  change repeated (E 5) 7 ++ (repeated (longWord 15) 53 ++ (shortWord 15 ++ (B 5 ++ (repeated (E 5) 20 ++ X 5)))) = _
  have h : repeated (E 5) 7 ++ (repeated (longWord 15) 53 ++
      (shortWord 15 ++ (B 5 ++ (repeated (E 5) 20 ++ X 5)))) =
      (repeated (E 5) 7 ++ (E 5 ++ repeated (E 5) 20)) ++ X 5 := by
    conv_rhs => arg 1; arg 2; arg 1; rw [hE]
    simp only [List.append_assoc]
  rw [h,←repeated_succ,←repeat_add]

theorem hit :
    (run early (List.range 16)).rotate 7 = (run late (List.range 16)).rotate 9 := by
  decide +kernel

theorem no_six {α : Type} {p : List α} {ds : List Nat}
    (hp : p.length=16) (hn : NoRepeat p ds) :
    ¬ repeated (gapWord 5 30 (X 5)) 6 <:+: ds := by
  intro hf
  obtain ⟨a,c,hac⟩ := hf
  let mid := earlyRest ++ repeated (raw w) 4 ++ raw latePart
  have hm : raw late = raw early ++ mid := by
    change repeated (raw w) 5 ++ raw latePart = _
    rw [show 5=4+1 by decide,repeated_succ]
    nth_rw 1 [←early_split]
    simp [mid,List.append_assoc]
  have hfull : repeated (gapWord 5 30 (X 5)) 6 = raw late ++ 0::lateTail := by
    change repeated (gapWord 5 30 (X 5)) 6 = (repeated (raw w) 5 ++ raw latePart) ++ _
    rw [List.append_assoc,late_split,←raw_w]
    have hx := repeat_add (raw w) 5 1
    simpa only [show repeated (raw w) 1=raw w by simp [repeated]] using hx
  have hhead : mid.head?=some 0 := by
    rfl
  have he : ds = (a++raw early) ++ mid ++ 0::(lateTail++c) := by
    rw [←hac,hfull,hm]
    simp only [List.append_assoc,List.cons_append]
  apply hn _ _ 0 0 _ 7 9 hhead he (by omega) (by omega)
  have hh := hit
  rw [correct,correct] at hh
  have hLift := rotation_lift (walk p a) 16 ((walk_len p a).trans hp) _ _ 7 9 hh
  simpa only [hm,walk_app] using hLift

#print axioms hit
#print axioms no_six
end Pure538
