import Interface513
import Algebra512
namespace Defects513
open Action513 Index513 Defect464 FixedHeld447 PeriodTable464 CropTable465 Words513 Crops513

local notation "ZZ" g => Z (3*g)
local notation "RR" g => R (3*g)
local notation "LL" g => CropGroup512.l (ZZ g) (RR g)
local notation "SS" g => CropGroup512.s (ZZ g) (RR g)
local notation "WW" g => (LL g)^(g-2)
local notation "AA" g => CropGroup512.a (ZZ g) (RR g)
local notation "BB" g => CropGroup512.b (ZZ g) (RR g) (WW g)
local notation "EE" g => CropGroup512.e (ZZ g) (RR g) (WW g)

def CX (g : Nat) := (EE g)⁻¹*(LL g)⁻¹
def CY (g : Nat) := (EE g)⁻¹*(AA g)*(LL g)⁻¹*(AA g)⁻¹

theorem gx_model (g r : Nat) (hg : 4≤g) (hr : 2≤r)
    (hE : walk (List.range (3*g+1)) (repeated (E g) r)=List.range (3*g+1)) :
    Models (3*g) (gapWord g r (X g)) (Algebra512.gx (LL g) (AA g) (BB g)) := by
  have hl := append (append (rep (long_model (3*g) (by omega)) (g*(2*g+1)-3))
      (short_model (3*g) (by omega))) (b_model g hg)
  have hb : 3≤g*(2*g+1) :=
    le_trans (by omega : 3≤g) (Nat.le_mul_of_pos_right _ (by omega))
  have he : (LL g)^(g*(2*g+1)-3)*(SS g)*(BB g) = (LL g)⁻¹*(EE g) := by
    rw [pow_near _ _ 3 hb (long_period g hg)]
    unfold CropGroup512.e CropGroup512.a
    simp only [pow_succ,pow_zero,one_mul,mul_inv_rev]
    group
  rw [he] at hl
  have h : Models (3*g) (X g) ((LL g)⁻¹*(EE g)) := hl
  have ht := append (rep (e_model g hg) (r-2)) h
  rw [e_near g r hg hr hE] at ht
  exact ht

theorem gy_model (g r : Nat) (hg : 4≤g) (hr : 2≤r)
    (hE : walk (List.range (3*g+1)) (repeated (E g) r)=List.range (3*g+1)) :
    Models (3*g) (gapWord g r (Y g)) (Algebra512.gy (LL g) (AA g) (BB g)) := by
  have ht := append (rep (e_model g hg) (r-2)) (append (a_model g hg) (yt_model g hg))
  rw [e_near g r hg hr hE] at ht
  simpa only [gapWord,Y,Algebra512.gy,Algebra512.e,CropGroup512.e,mul_assoc] using ht

theorem of_orders {g r rx ry : Nat} (hg : 4≤g) (hr : 2≤r)
    (hE : walk (List.range (3*g+1)) (repeated (E g) r)=List.range (3*g+1))
    (hx : (CX g)^rx=1) (hy : (CY g)^ry=1) :
    Transport511.ReturnData g r rx ry := by
  have cx : ((Algebra512.gx (LL g) (AA g) (BB g))^rx)=1 :=
    Algebra512.transferReturn _ _ _ _ (Algebra512.conjugate_X (LL g) (AA g) (BB g)) hx
  have cy : ((Algebra512.gy (LL g) (AA g) (BB g))^ry)=1 :=
    Algebra512.transferReturn _ _ _ _ (Algebra512.conjugate_Y (LL g) (AA g) (BB g)) hy
  have mx := rep (gx_model g r hg hr hE) rx (fun i => i.val)
  have my := rep (gy_model g r hg hr hE) ry (fun i => i.val)
  rw [cx,ofFn_val] at mx
  rw [cy,ofFn_val] at my
  have hi : applyP (fun i : Fin (3*g+1) => i.val) 1 = List.range (3*g+1) := ofFn_val (3*g)
  rw [hi] at mx my
  exact Interface513.of_returns hg hr hE mx my

#print axioms of_orders
end Defects513
