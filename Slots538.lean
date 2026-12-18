import Fast535
namespace Slots538
open FixedHeld447 Defect464 PeriodTable464 CropTable465 Literal470 Fast535
set_option maxHeartbeats 2000000

theorem reject_pure (w early latePart : Prog) (k n i j u e : Nat)
    (earlyRest lateTail : List Nat)
    (hl : raw latePart ++ e::lateTail = raw w)
    (he : raw early ++ earlyRest = raw w)
    (hhead : (earlyRest ++ repeated (raw w) k ++ raw latePart).head? = some u)
    (hi : i<n-u) (hj : j<n-e)
    (h : (run early (List.range n)).rotate i =
      (run (.seq (.rep w (k+1)) latePart) (List.range n)).rotate j)
    {α : Type} {p : List α} {ds : List Nat} (hp : p.length=n) (hn : NoRepeat p ds) :
    ¬ repeated (raw w) (k+2) <:+: ds := by
  intro hf
  obtain ⟨a,c,hac⟩ := hf
  let mid := earlyRest ++ repeated (raw w) k ++ raw latePart
  let late := Prog.seq (.rep w (k+1)) latePart
  change (run early (List.range n)).rotate i = (run late (List.range n)).rotate j at h
  have hm : raw late = raw early ++ mid := by
    change repeated (raw w) (k+1) ++ raw latePart = _
    rw [repeated_succ]
    nth_rw 1 [←he]
    simp [mid,List.append_assoc]
  have hfull : repeated (raw w) (k+2) = raw late ++ e::lateTail := by
    change repeated (raw w) (k+2) = (repeated (raw w) (k+1) ++ raw latePart) ++ _
    rw [List.append_assoc,hl]
    have hx := repeat_add (raw w) (k+1) 1
    simpa only [show repeated (raw w) 1=raw w by simp [repeated]] using hx
  have hds : ds = (a++raw early) ++ mid ++ e::(lateTail++c) := by
    rw [←hac,hfull,hm]
    simp only [List.append_assoc,List.cons_append]
  apply hn _ _ u e _ i j hhead hds (by omega) (by omega)
  rw [correct,correct] at h
  have hLift := rotation_lift (walk p a) n ((walk_len p a).trans hp) _ _ i j h
  change (walk p (a++raw early)).rotate i = (walk (walk p (a++raw early)) mid).rotate j
  simpa only [hm,walk_app] using hLift

#print axioms reject_pure
end Slots538
