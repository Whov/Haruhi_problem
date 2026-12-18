import Fast535
import LiteralY531
namespace Chart535
open Defect464 FixedHeld447 PeriodTable464 CropTable465 Action513 Index513 Words513 Crops513
open Fast535
local notation "ZZ" g => Z (3*g)
local notation "RR" g => R (3*g)
local notation "LL" g => CropGroup512.l (ZZ g) (RR g)
local notation "SS" g => CropGroup512.s (ZZ g) (RR g)
local notation "AA" g => CropGroup512.a (ZZ g) (RR g)
local notation "BB" g => CropGroup512.b (ZZ g) (RR g) ((LL g)^(g-2))
local notation "EE" g => CropGroup512.e (ZZ g) (RR g) ((LL g)^(g-2))
local notation "CX" g => Defects513.CX g

def ScalarGoal (g : ℕ) : Prop :=
    (LL g)^(g/2-2)*(ZZ g)^(3*g/2-1) =
    (EE g)*(CX g)^g*(EE g)⁻¹ *
      ((LL g)^(g*(2*g+1)/2-2)*(ZZ g)^(3*g/2-3))*(RR g)^2

theorem x_model (g : ℕ) (hg : 4≤g) :
    Models (3*g) (X g) ((LL g)⁻¹*(EE g)) := by
  have hl := append (append (rep (long_model (3*g) (by omega)) (g*(2*g+1)-3))
      (short_model (3*g) (by omega))) (b_model g hg)
  have hb : 3≤g*(2*g+1) := le_trans (by omega : 3≤g) (Nat.le_mul_of_pos_right _ (by omega))
  have he : (LL g)^(g*(2*g+1)-3)*(SS g)*(BB g) = (LL g)⁻¹*(EE g) := by
    rw [pow_near _ _ 3 hb (long_period g hg)]
    unfold CropGroup512.e CropGroup512.a
    simp only [pow_succ,pow_zero,one_mul,mul_inv_rev]
    group
  rwa [he] at hl

theorem bridge (g r : ℕ) (hg : 4≤g) (hr : 2≤r) (h : ScalarGoal g)
    (hE : walk (List.range (3*g+1)) (repeated (E g) r)=List.range (3*g+1)) :
    Fast535.Hit g r := by
  have hel := append (rep (long_model (3*g) (by omega)) (g/2-2))
    (zeros_model (3*g) (3*g/2-1) (by omega))
  change Models (3*g) (raw (early g)) _ at hel
  have hj := rep (e_model g hg) (r-2)
  rw [e_near g r hg hr hE] at hj
  have hXJ := append (x_model g hg) hj
  have ha : (LL g)⁻¹ * (EE g) * ((EE g)⁻¹)^2 = (EE g) * (CX g) * (EE g)⁻¹ := by
    unfold Defects513.CX
    group
  simp only [pow_two] at ha
  rw [ha] at hXJ
  have hbig := append (rep hXJ g)
    (append (rep (long_model (3*g) (by omega)) (g*(2*g+1)/2-2))
      (zeros_model (3*g) (3*g/2-3) (by omega)))
  change Models (3*g) (repeated (X g ++ repeated (E g) (r-2)) g ++
    (repeated (longWord (3*g)) (g*(2*g+1)/2-2) ++ List.replicate (3*g/2-3) 0)) _ at hbig
  have hrw : raw (late g r) = repeated (X g ++ repeated (E g) (r-2)) g ++
    (repeated (longWord (3*g)) (g*(2*g+1)/2-2) ++ List.replicate (3*g/2-3) 0) := by
    simp only [late,raw,raw_x,raw_j,lead,long]
  rw [←hrw] at hbig
  have hpow (k : ℕ) : ((EE g) * (CX g) * (EE g)⁻¹)^k = (EE g) * (CX g)^k * (EE g)⁻¹ := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ,pow_succ (CX g),ih]; group
  rw [hpow] at hbig
  unfold Fast535.Hit
  rw [correct,correct,←ofFn_val,hel (fun i => i.val),hbig (fun i => i.val)]
  unfold ScalarGoal at h
  rw [h]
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
  simp only [Equiv.Perm.mul_apply]
  rw [hh]

theorem cx_small_power (g m k : ℕ) (hg : 4≤g) (hk : k<g) :
    ((DefectChart512.X (3*g))^[m]) (Orders513.small g k) =
      Orders513.small g ((k+m)%g) := by
  exact Period448.phase (by omega) (Orders513.small_step g · hg) m k hk

theorem cx_big_power (g m k : ℕ) (hg : 4≤g) (hk : k<2*g+1) :
    ((DefectChart512.X (3*g))^[m]) (Orders513.big g k) =
      Orders513.big g ((k+m)%(2*g+1)) := by
  exact Period448.phase (by omega) (Orders513.big_step g · hg) m k hk

#print axioms bridge
end Chart535
