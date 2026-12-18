import Family538
import Defects513
namespace ScalarFamily538
open FixedHeld447 Defect464 PeriodTable464 CropTable465 Literal470 Fast535
open Action513 Index513 Words513 Crops513
set_option maxHeartbeats 2200000

local notation "RR" g => R (3*g)
local notation "ZZ" g => Z (3*g)
local notation "LL" g => CropGroup512.l (ZZ g) (RR g)
local notation "AA" g => CropGroup512.a (ZZ g) (RR g)
local notation "BB" g => CropGroup512.b (ZZ g) (RR g) ((LL g)^(g-2))
local notation "EE" g => CropGroup512.e (ZZ g) (RR g) ((LL g)^(g-2))
local notation "CX" g => Defects513.CX g

def Goal (g : ℕ) : Prop :=
  (EE g)*(ZZ g)^(3*g-2)*(RR g)^2*((LL g)^(g*(2*g+1)-g-3))⁻¹*(EE g)^2 =
    (CX g)^(2*g-3)

private theorem lateModel (g r : ℕ) (hg : 4≤g) (hr : 3≤r)
    (hE : walk (List.range (3*g+1)) (repeated (E g) r) = List.range (3*g+1)) :
    Models (3*g) (raw (.seq (.rep (Family538.w g r) (2*g-3)) (Family538.lp g r)))
      ((EE g)⁻¹*(CX g)^(2*g-3)*(EE g)*(((EE g)^3)⁻¹*((LL g)^(g*(2*g+1)-g-3)))) := by
  have hW := Defects513.gx_model g r hg (by omega) hE
  have he : Algebra512.gx (LL g) (AA g) (BB g) = (EE g)⁻¹*(CX g)*(EE g) := by
    unfold Algebra512.gx Algebra512.e Defects513.CX CropGroup512.e
    group
  rw [he,←Family538.rw_eq] at hW
  have hp (k : ℕ) : ((EE g)⁻¹*(CX g)*(EE g))^k = (EE g)⁻¹*(CX g)^k*(EE g) := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ,pow_succ (CX g),ih]; group
  have hJcut := rep (e_model g hg) (r-3)
  rw [pow_near _ r 3 hr (model_return (rep (e_model g hg) r) hE)] at hJcut
  have hLate := append (rep hW (2*g-3))
    (append hJcut (rep (long_model (3*g) (by omega)) (g*(2*g+1)-g-3)))
  have hb : raw (Family538.lp g r) =
      repeated (E g) (r-3) ++ repeated (longWord (3*g)) (g*(2*g+1)-g-3) := by
    simp only [Family538.lp,lead,raw,raw_ee,long,List.replicate_zero,List.append_nil]
  rw [←hb,hp] at hLate
  exact hLate

private theorem algebra {G : Type} [Group G] (e z r l c : G)
    (h : e*z*r^2*l⁻¹*e^2=c) :
    z*r = (e⁻¹*c*e*((e^3)⁻¹*l))*r⁻¹ := by
  rw [←h]
  simp only [pow_succ,pow_zero,one_mul]
  group

private theorem rotations (g : ℕ) (a b : Equiv.Perm (Fin (3*g+1)))
    (ht : a*(RR g)=b*(RR g)⁻¹) :
    (applyP (fun i => i.val) a).rotate 1 = (applyP (fun i => i.val) b).rotate (3*g) := by
  apply List.ext_getElem (by simp [applyP])
  intro j hj hj'
  simp only [List.getElem_rotate,List.getElem_ofFn,applyP,List.length_ofFn]
  have hj0 : j<3*g+1 := by simpa [applyP] using hj'
  have hrp : (⟨(j+1)%(3*g+1),Nat.mod_lt _ (by omega)⟩ : Fin (3*g+1)) = (RR g) ⟨j,hj0⟩ := by
    apply Fin.ext
    change (j+1)%(3*g+1) = if j=3*g then 0 else j+1
    split_ifs with hs
    · rw [hs,Nat.mod_self]
    · exact Nat.mod_eq_of_lt (by omega)
  have hrm : (⟨(j+3*g)%(3*g+1),Nat.mod_lt _ (by omega)⟩ : Fin (3*g+1)) = (RR g)⁻¹ ⟨j,hj0⟩ := by
    apply Fin.ext
    change (j+3*g)%(3*g+1) = if j=0 then 3*g else j-1
    split_ifs with hs
    · rw [hs,zero_add,Nat.mod_eq_of_lt (by omega)]
    · rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]
      omega
  rw [hrp,hrm]
  exact congrArg (fun q : Equiv.Perm (Fin (3*g+1)) => (q ⟨j,hj0⟩).val) ht

theorem transfer (g r : ℕ) (hg : 4≤g) (hr : 3≤r) (h : Goal g)
    (hE : walk (List.range (3*g+1)) (repeated (E g) r) = List.range (3*g+1)) :
    Family538.Hit g r := by
  have hEarly := zeros_model (3*g) (3*g-2) (by omega)
  change Models (3*g) (raw (Family538.ep g)) _ at hEarly
  have hLate := lateModel g r hg hr hE
  unfold Family538.Hit
  rw [correct,correct,←ofFn_val,hEarly (fun i => i.val),hLate (fun i => i.val)]
  exact rotations g _ _ (algebra _ _ _ _ _ h)

#print axioms transfer
end ScalarFamily538
