import Words513
namespace Crops513
open Action513 Index513 Defect464 FixedHeld447 PeriodTable464 CropTable465 Words513

local notation "ZZ" g => Z (3*g)
local notation "RR" g => R (3*g)
local notation "LL" g => CropGroup512.l (ZZ g) (RR g)
local notation "SS" g => CropGroup512.s (ZZ g) (RR g)
local notation "UU" g => CropGroup512.u (ZZ g) (RR g)
local notation "WW" g => (LL g)^(g-2)
local notation "AA" g => CropGroup512.a (ZZ g) (RR g)
local notation "BB" g => CropGroup512.b (ZZ g) (RR g) (WW g)
local notation "EE" g => CropGroup512.e (ZZ g) (RR g) (WW g)

theorem long_period (g : Nat) (hg : 4≤g) : (LL g)^(g*(2*g+1))=1 := by
  apply model_return (rep (long_model (3*g) (by omega)) (g*(2*g+1)))
  have hp : Period448.period g 2 = g*(2*g+1) := by
    unfold Period448.period Period448.A Period448.B
    simp
    exact Nat.mul_comm _ _
  have h := Assembly448.literal_return g 2 (List.range (3*g+1)) (by simp) (by omega) (by decide)
  simpa only [hp,show 3*g+2-2=3*g by omega,repeated,longWord] using h

theorem a_model (g : Nat) (hg : 4≤g) : Models (3*g) (A g) (AA g) := by
  unfold A
  have h := append (rep (long_model (3*g) (by omega)) (g*(2*g+1)-2))
    (short_model (3*g) (by omega))
  have hp : 2≤g*(2*g+1) :=
    le_trans (by omega : 2≤g) (Nat.le_mul_of_pos_right _ (by omega))
  rw [pow_near _ _ 2 hp (long_period g hg)] at h
  simpa only [CropGroup512.a,pow_two,mul_inv_rev] using h

theorem b_model (g : Nat) (hg : 4≤g) : Models (3*g) (B g) (BB g) := by
  unfold B CropGroup512.b
  exact append (rep (long_model (3*g) (by omega)) (g-2)) (short_model (3*g) (by omega))

theorem e_model (g : Nat) (hg : 4≤g) : Models (3*g) (E g) (EE g) :=
  append (a_model g hg) (b_model g hg)

theorem yt_model (g : Nat) (hg : 4≤g) :
    Models (3*g) (Ytail g) ((LL g)⁻¹*BB g) := by
  have h := append (rep (long_model (3*g) (by omega)) (g-3)) (short_model (3*g) (by omega))
  have h' : Models (3*g) (Ytail g) ((LL g)^(g-3)*(SS g)) := h
  have he : (LL g)⁻¹ * (BB g) = (LL g)^(g-3)*(SS g) := by
    unfold CropGroup512.b
    rw [show g-2=(g-3)+1 by omega,pow_succ']
    group
  rw [he]
  exact h'

theorem e_near (g r : Nat) (hg : 4≤g) (hr : 2≤r)
    (hE : walk (List.range (3*g+1)) (repeated (E g) r)=List.range (3*g+1)) :
    (EE g)^(r-2)=(EE g)⁻¹*(EE g)⁻¹ := by
  rw [pow_near _ r 2 hr (model_return (rep (e_model g hg) r) hE),pow_two,mul_inv_rev]

theorem xy_crop (g r : Nat) (hg : 4≤g) (hr : 2≤r)
    (hE : walk (List.range (3*g+1)) (repeated (E g) r)=List.range (3*g+1)) :
    walk (List.range (3*g+1)) (crop g r) = (List.range (3*g+1)).rotate (3*g-3) := by
  have h := append (append (append (suffix_model (3*g) (by omega)) (b_model g hg))
      (rep (e_model g hg) (r-2))) (append (a_model g hg) (yt_model g hg))
  rw [e_near g r hg hr hE] at h
  have hd := (CropGroup512.reductions (ZZ g) (RR g) (g-2)
    (Q_involution (3*g) (by omega))).2
  have hm : Models (3*g) (crop g r) ((RR g)⁻¹*(RR g)⁻¹*(RR g)⁻¹*(RR g)⁻¹) := by
    rw [←hd]
    simpa only [CropTable465.crop,pre,post,List.append_assoc,mul_assoc] using h
  rw [←ofFn_val,hm,←rotate4neg (3*g) (by omega)]

theorem y_crop (g r : Nat) (hg : 4≤g) (hr : 2≤r)
    (hE : walk (List.range (3*g+1)) (repeated (E g) r)=List.range (3*g+1)) :
    walk (List.range (3*g+1)) (yc g r) = (List.range (3*g+1)).rotate (3*g-1) := by
  have h := append (append (append (append (Words513.zero (3*g) (by omega))
      (suffix_model (3*g) (by omega))) (yt_model g hg))
      (rep (e_model g hg) (r-2))) (append (append (a_model g hg)
        (rep (long_model (3*g) (by omega)) (g-2))) (zeros_model (3*g) (3*g-3) (by omega)))
  rw [e_near g r hg hr hE,z_near (3*g) (by omega)] at h
  have hd := (CropGroup512.reductions (ZZ g) (RR g) (g-2)
    (Q_involution (3*g) (by omega))).1
  have hm : Models (3*g) (yc g r) ((RR g)⁻¹*(RR g)⁻¹) := by
    rw [←hd]
    simpa only [yc,yp,ye,List.append_assoc,mul_assoc] using h
  rw [←ofFn_val,hm,←rotate2neg (3*g) (by omega)]

#print axioms xy_crop
#print axioms y_crop
end Crops513
