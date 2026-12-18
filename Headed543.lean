import Fast535
import ActualY531
namespace Headed543
open Fast535 Defect464 FixedHeld447 PeriodTable464 Literal470 CropTable465
set_option maxRecDepth 24000
set_option maxHeartbeats 3000000
theorem append_reps (a b : List Nat) (k : Nat) :
  repeated (a++b) k ++ a = a ++ repeated (b++a) k := by
  induction k with
  | zero => simp [repeated]
  | succ k ih => rw [repeated_succ,repeated_succ]; simpa only [List.append_assoc] using congrArg ((a++b) ++ ·) ih
theorem no_headedX {α : Type} {p : List α} {ds : List Nat}
    (g r : ℕ) (hg : 4≤g) (hp : p.length=3*g+1) (hn : NoRepeat p ds)
    (h : Hit g r) :
    ¬ (X g ++ repeated (gapWord g r (X g)) g ++ [0]) <:+: ds := by
  intro hf
  obtain ⟨a,c,hac⟩ := hf
  have hP : g≤g*(2*g+1) := Nat.le_mul_of_pos_right _ (by omega)
  have hP' : 4≤g*(2*g+1) := by
    have h2 := Nat.mul_le_mul_left g (show 2≤2*g+1 by omega)
    omega
  have he := split_x g (g/2-2) (3*g/2-1) (by omega) (by omega)
  have hl := split_x g (g*(2*g+1)/2-2) (3*g/2-3) (by omega) (by omega)
  change raw (early g) ++ raw (tailEarly g) = X g at he
  change _ ++ raw (tailLate g) = X g at hl
  let jj := raw (j g r)
  have hbefore : raw (late g r) = raw (early g) ++ raw (Between g r) := by
    unfold late Between
    simp only [raw,raw_x]
    have hr := repeated_succ (X g ++ raw (j g r)) (g-1)
    rw [Nat.sub_add_cancel (by omega : 1≤g)] at hr
    rw [hr,←he]
    simp only [List.append_assoc]
  have hfull : X g ++ repeated (gapWord g r (X g)) g =
      raw (late g r) ++ raw (tailLate g) := by
    simp only [gapWord,←raw_j g r]
    change X g ++ repeated (jj++X g) g = _
    rw [← append_reps (X g) jj g]
    simp only [late,raw,raw_x,jj,List.append_assoc]
    rw [hl]
  have hEhead : (raw (Between g r)).head? = some 0 := by
    let k := 3*g-2-(3*g/2-1)
    have hk : 0<k := by dsimp [k]; omega
    simp only [Between,tailEarly,rest,raw,List.append_assoc]
    obtain ⟨l,hl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    change (List.replicate k 0 ++ _).head? = some 0
    rw [hl,List.replicate_succ]
    rfl
  have hLhead : ∃ c', raw (tailLate g)=0::c' := by
    let j := 3*g-2-(3*g/2-3)
    have hj : 0<j := by dsimp [j]; omega
    refine ⟨List.replicate (j-1) 0 ++ [2] ++
      repeated (longWord (3*g)) (g*(2*g+1)-3-(g*(2*g+1)/2-2)-1) ++
      shortWord (3*g) ++ B g, ?_⟩
    simp only [tailLate,rest,raw,long,short]
    change List.replicate j 0 ++ _ = _
    rw [show j=j-1+1 by omega,List.replicate_succ]
    simp only [List.cons_append,List.append_assoc,Nat.add_sub_cancel]
  obtain ⟨c',hc'⟩ := hLhead
  have heq : ds=(a++raw (early g))++raw (Between g r)++0::(c'++[0]++c) := by
    rw [←hac,hfull,hbefore,hc']
    simp only [List.append_assoc,List.cons_append,List.singleton_append]
  apply hn _ _ 0 0 _ 0 2 hEhead heq (by omega) (by omega)
  unfold Hit at h
  rw [correct,correct] at h
  have hf := rotation_lift (walk p a) (3*g+1) ((walk_len p _).trans hp)
    (raw (early g)) (raw (late g r)) 0 2 (by simpa only [List.rotate_zero] using h)
  simpa only [hbefore,walk_app] using hf


open ActualY531
theorem no_headedY {α : Type} {p : List α} {raw : List ℕ} (g r : ℕ)
    (hg : 4≤g) (hr : 2≤r) (hCore : LiteralY531.ScalarHit g)
    (hE : walk (List.range (3*g+1)) (repeated (E g) r)=List.range (3*g+1))
    (hp : p.length=3*g+1) (hn : NoRepeat p raw) :
    ¬ (Y g ++ repeated (gapWord g r (Y g)) 3 ++ [0]) <:+: raw := by
  intro hf
  obtain ⟨a,c,hac⟩ := hf
  obtain ⟨mid,hm⟩ := prefix_cut g r hg
  have hraw : raw=(a++ActualY531.pre g)++(0::mid)++2::(0::c) := by
    rw [←hac,←full_close,hm]
    simp [List.append_assoc]
  apply hn (a++ActualY531.pre g) (0::mid) 0 2 (0::c) 2 0 rfl hraw
    (by omega) (by omega)
  have h0 := list_chart g r hg hr hCore hE
  rw [hm,walk_app] at h0
  let q := walk p a
  have hq : q.length=3*g+1 := (walk_len p _).trans hp
  have hq0 : q≠[] := by intro h; simp [h] at hq
  obtain ⟨v,vs,hv⟩ := List.exists_cons_of_ne_nil hq0
  let f := fun k : ℕ => q[k]?.getD v
  have hmap : (List.range (3*g+1)).map f=q := by
    apply List.ext_getElem (by simp [hq])
    intro i hi hj
    simp [f,List.getElem?_eq_getElem hj]
  have h := congrArg (List.map f) h0
  simp only [List.map_rotate,←walk_map,hmap] at h
  simpa only [walk_app,List.rotate_zero,q] using h


#print axioms no_headedX
#print axioms no_headedY
end Headed543
