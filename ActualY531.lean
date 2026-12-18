import LiteralY531

namespace ActualY531
open Function FixedHeld447 Defect464 PeriodTable464 CropTable465 Action513 Index513 Words513 Crops513
open Literal470 Join471.Trace471
local notation "ZZ" g => Z (3*g)
local notation "RR" g => R (3*g)
local notation "LL" g => CropGroup512.l (ZZ g) (RR g)
local notation "AA" g => CropGroup512.a (ZZ g) (RR g)
local notation "BB" g => CropGroup512.b (ZZ g) (RR g) ((LL g)^(g-2))
local notation "EE" g => CropGroup512.e (ZZ g) (RR g) ((LL g)^(g-2))
local notation "CY" g => Defects513.CY g
local notation "T2" g => (RR g)⁻¹*(RR g)⁻¹*ZZ g
set_option maxHeartbeats 1000000

def pre (g : ℕ) :=
  repeated (longWord (3*g)) (2*g-2) ++ List.replicate (3*g-7) 0
def yp (g : ℕ) := A g ++ repeated (longWord (3*g)) (g-3) ++ List.replicate (3*g-3) 0
def full (g r : ℕ) := Y g ++ repeated (gapWord g r (Y g)) 2 ++ repeated (E g) (r-2) ++ yp g

theorem splitY (g : ℕ) : Y g=yp g++[2] := by
  simp [Y,Ytail,yp,shortWord,List.append_assoc]

theorem full_close (g r : ℕ) :
    full g r ++ [2] = Y g ++ repeated (gapWord g r (Y g)) 3 := by
  simp only [full,List.append_assoc,←splitY]
  have app (w : List Nat) : repeated w 2 ++ w = repeated w 3 := by simp [repeated]
  have h : repeated (gapWord g r (Y g)) 2 ++
      (repeated (E g) (r-2) ++ Y g) = repeated (gapWord g r (Y g)) 3 :=
    app _
  rw [h]

private theorem model_uniq {D : ℕ} {w : List Nat}
    {e f : Equiv.Perm (Fin (D+1))} (he : Models D w e) (hf : Models D w f) : e=f := by
  apply Equiv.ext
  intro i
  apply Fin.ext
  exact Option.some.inj ((ModelValues513.get_model he i).symm.trans
    (ModelValues513.get_model hf i))

theorem cut_model (g r : ℕ) (hg : 4≤g) (hr : 2≤r)
    (hE : walk (List.range (3*g+1)) (repeated (E g) r)=List.range (3*g+1)) :
    Models (3*g) (full g r) ((EE g)*((CY g)^4)*(EE g)*(T2 g)⁻¹) := by
  have hm0 := append (append (a_model g hg) (rep (long_model (3*g) (by omega)) (g-3)))
    (zeros_model (3*g) (3*g-3) (by omega))
  have hm : Models (3*g) (yp g) ((AA g)*((LL g)^(g-3))*(ZZ g)^(3*g-3)) := hm0
  have hY : Models (3*g) (Y g) ((EE g)*(CY g)*(EE g)) := by
    have h := append (a_model g hg) (yt_model g hg)
    have hf : (EE g)*(CY g)*(EE g) = (AA g)*((LL g)⁻¹*BB g) := by
      unfold Defects513.CY CropGroup512.e
      group
    rw [hf]
    exact h
  have hW : Models (3*g) (gapWord g r (Y g)) ((EE g)⁻¹*(CY g)*(EE g)) := by
    have h := Defects513.gy_model g r hg hr hE
    have hf : Algebra512.gy (LL g) (AA g) (BB g) = (EE g)⁻¹*(CY g)*(EE g) := by
      unfold Algebra512.gy Algebra512.e Defects513.CY CropGroup512.e
      group
    rwa [hf] at h
  have hpre := append (append (append hY (rep hW 2)) (rep (e_model g hg) (r-2))) hm
  change Models (3*g) (full g r) _ at hpre
  have htot := append hpre (Words513.two (3*g) (by omega))
  rw [full_close] at htot
  have htot' := append hY (rep hW 3)
  have hident := model_uniq htot htot'
  have hconj :
      ((EE g)*(CY g)*(EE g))*(((EE g)⁻¹*(CY g)*(EE g))^3) = (EE g)*((CY g)^4)*(EE g) := by
    simp only [pow_succ,pow_zero,one_mul]
    group
  rw [hconj] at hident
  have hh := congrArg (fun e => e*(T2 g)⁻¹) hident
  rw [mul_assoc,mul_inv_cancel,mul_one] at hh
  exact hh ▸ hpre

theorem list_chart (g r : ℕ) (hg : 4≤g) (hr : 2≤r) (hCore : LiteralY531.ScalarHit g)
    (hE : walk (List.range (3*g+1)) (repeated (E g) r)=List.range (3*g+1)) :
    (walk (List.range (3*g+1)) (pre g)).rotate 2 =
      walk (List.range (3*g+1)) (full g r) := by
  have hl := append (rep (long_model (3*g) (by omega)) (2*g-2))
    (zeros_model (3*g) (3*g-7) (by omega))
  change Models (3*g) (pre g) _ at hl
  have h := LiteralY531.chart g hg hCore
  rw [←ofFn_val,hl (fun i => i.val),cut_model g r hg hr hE (fun i => i.val)]
  rw [←h]
  apply List.ext_getElem (by simp [applyP])
  intro j hj hj'
  simp only [List.getElem_rotate,List.getElem_ofFn,applyP,List.length_ofFn]
  have hj0 : j<3*g+1 := by simpa [applyP] using hj'
  have hh : (⟨(j+2)%(3*g+1),Nat.mod_lt _ (by omega)⟩ : Fin (3*g+1)) =
      ((RR g)^2) ⟨j,hj0⟩ := by
    apply Fin.ext
    rw [LiteralY531.rotval _ (by omega)]
    change (j+2)%(3*g+1)=FourY531.r2 (3*g) j
    unfold FourY531.r2
    split_ifs with hp
    · exact Nat.mod_eq_of_lt hp
    · rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]
  simpa only [Equiv.Perm.mul_apply] using
    congrArg (fun i : Fin (3*g+1) => (((LL g)^(2*g-2)*(ZZ g)^(3*g-7)) i).val) hh

theorem prefix_cut (g r : ℕ) (hg : 4≤g) :
    ∃ mid, full g r=pre g++0::mid := by
  have rep_add (w : List Nat) (a b : ℕ) : repeated w (a+b)=repeated w a++repeated w b := by
    simp only [repeated,List.replicate_add,List.flatten_append]
  have hp : 3*g≤g*(2*g+1) := by
    simpa [Nat.mul_comm] using Nat.mul_le_mul_left g (show 3≤2*g+1 by omega)
  let k := g*(2*g+1)-2-(2*g-2)-1
  have h : g*(2*g+1)-2=(2*g-2)+(k+1) := by dsimp [k]; omega
  have hs : longWord (3*g) = List.replicate (3*g-7) 0 ++ (0::List.replicate 4 0 ++ [2]) := by
    unfold longWord
    rw [show 3*g-2=(3*g-7)+5 by omega,List.replicate_add]
    simp only [List.append_assoc,List.replicate_succ]
  have hY : Y g = repeated (longWord (3*g)) (2*g-2) ++
      longWord (3*g) ++ repeated (longWord (3*g)) k ++ shortWord (3*g) ++ Ytail g := by
    unfold Y A
    rw [h,rep_add,repeated_succ]
    simp only [List.append_assoc]
  refine ⟨List.replicate 4 0 ++ [2] ++
    repeated (longWord (3*g)) k ++ shortWord (3*g) ++
    Ytail g ++ repeated (gapWord g r (Y g)) 2 ++ repeated (E g) (r-2) ++ yp g,?_⟩
  unfold full pre
  nth_rw 1 [hY]
  rw [hs]
  simp only [List.append_assoc,List.cons_append,List.singleton_append]


theorem no_fourY {α : Type} {p : List α} {raw : List ℕ} (g r : ℕ)
    (hg : 4≤g) (hr : 2≤r) (hCore : LiteralY531.ScalarHit g)
    (hE : walk (List.range (3*g+1)) (repeated (E g) r)=List.range (3*g+1))
    (hp : p.length=3*g+1) (hn : NoRepeat p raw) :
    ¬ (repeated (gapWord g r (Y g)) 4 ++ [0]) <:+: raw := by
  intro hf
  obtain ⟨a,c,hac⟩ := hf
  obtain ⟨mid,hm⟩ := prefix_cut g r hg
  let d := repeated (E g) (r-2)
  have hrep : repeated (gapWord g r (Y g)) 4 =
      d ++ (Y g ++ repeated (gapWord g r (Y g)) 3) := by
    rw [repeated_succ]; simp [d,gapWord,List.append_assoc]
  have hraw : raw=(a++d++pre g)++(0::mid)++2::(0::c) := by
    rw [←hac,hrep,←full_close,hm]
    simp [List.append_assoc]
  apply hn (a++d++pre g) (0::mid) 0 2 (0::c) 2 0 rfl hraw
    (by omega) (by omega)
  have h0 := list_chart g r hg hr hCore hE
  rw [hm,walk_app] at h0
  let q := walk p (a++d)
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

#print axioms no_fourY
end ActualY531
