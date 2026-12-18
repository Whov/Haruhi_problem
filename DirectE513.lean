import Phase511
import Chart511
import Interior511
open Function
namespace DirectE513
open Phase511 Short511 Inverse511 Geometry448 Assembly448

def linv (D i : Nat) : Nat :=
  if i=D then 0 else if i=D-1 then 2 else if i=D-2 then 1 else
  if i=D-3 then D-1 else if i=D-4 then D else i+3

theorem linv_eq (D i : Nat) (hD : 8≤D) (hi : i≤D) :
    fi D i = linv D i := by
  unfold fi linv
  rw [orbit_long _ _ (by omega)]
  unfold swing
  split_ifs <;>
    (try first | omega | (simp only [Nat.mod_eq_of_lt (by omega : D-4+2<D)] at *; omega))
  all_goals
    try rw [Nat.mod_eq_of_lt (by omega)] at *
    try rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at *
    try omega

theorem linv_range (D i : Nat) (hD : 8≤D) (hi : i≤D) : linv D i ≤ D := by
  unfold linv
  split_ifs <;> omega

def index (g j : Nat) := linv (3*g) (linv (3*g) (si (3*g) (advanceIndex g (si (3*g) j))))

theorem index_get (g j : Nat) {α : Type} (p : List α) (hp : p.length=3*g+1)
    (hg : 4≤g) (hj : j≤3*g) :
    (FixedHeld447.walk p (PeriodTable464.E g))[j]? = p[index g j]? := by
  rw [pair_get g j p hp hg hj]
  unfold pi index
  have hD : 8≤3*g := by omega
  have hs := si_range (3*g) j hD hj
  have ha := iterate_f_range (3*g) (g-2) _ (by omega) hs
  have he := advanceIndex_eq g _ hg hs
  rw [he] at ha
  rw [he,near_return g _ hg (si_range _ _ hD ha)]
  rw [linv_eq _ _ hD (si_range _ _ hD ha),linv_eq _ _ hD (linv_range _ _ hD (si_range _ _ hD ha))]


theorem edge0 (g : Nat) (hg : 4≤g) : index g (0) = Chart511.Eidx (3*g) (0) := by
  have ht : si (3*g) (0) = (3*g) := by simp (disch := omega) only [si,ite_eq_left,ite_eq_right,ite_true,ite_false] <;> omega
  have hm : ¬ (3*g)%3=1 := by omega
  have hc : codeA g (3*g) = (1) := by simp (disch := omega) only [codeA,ite_eq_left,ite_eq_right,ite_true,ite_false] <;> omega
  have hd : modOne ((1)+(g-2)) (2*g+1) = (g-1) := by simp (disch := omega) only [modOne,ite_eq_left,ite_eq_right,ite_true,ite_false] <;> omega
  have he : Period448.a g 2 (g-1) = (5) := by
    simp (disch := omega) only [Period448.a,ite_eq_left,ite_eq_right,ite_true,ite_false] <;> omega
  have hu : advanceIndex g (3*g) = (5) := by
    unfold advanceIndex
    rw [if_neg hm,hc,hd,he]
  have hv : si (3*g) (5) = (1) := by simp (disch := omega) only [si,ite_eq_left,ite_eq_right,ite_true,ite_false] <;> omega
  have hw : linv (3*g) (1) = (4) := by simp (disch := omega) only [linv,ite_eq_left,ite_eq_right,ite_true,ite_false] <;> omega
  have hr : linv (3*g) (4) = (7) := by simp (disch := omega) only [linv,ite_eq_left,ite_eq_right,ite_true,ite_false] <;> omega
  unfold index
  rw [ht,hu,hv,hw,hr]
  simp (disch := omega) only [Chart511.Eidx,ite_eq_left,ite_eq_right,ite_true,ite_false] <;> omega

theorem edge1 (g : Nat) (hg : 4≤g) : index g (1) = Chart511.Eidx (3*g) (1) := by
  have ht : si (3*g) (1) = (3*g-3) := by simp (disch := omega) only [si,ite_eq_left,ite_eq_right,ite_true,ite_false] <;> omega
  have hm : ¬ (3*g-3)%3=1 := by omega
  have hc : codeA g (3*g-3) = (g+2) := by simp (disch := omega) only [codeA,ite_eq_left,ite_eq_right,ite_true,ite_false] <;> omega
  have hd : modOne ((g+2)+(g-2)) (2*g+1) = (2*g) := by simp (disch := omega) only [modOne,ite_eq_left,ite_eq_right,ite_true,ite_false] <;> omega
  have he : Period448.a g 2 (2*g) = (3) := by
    simp (disch := omega) only [Period448.a,ite_eq_left,ite_eq_right,ite_true,ite_false] <;> omega
  have hu : advanceIndex g (3*g-3) = (3) := by
    unfold advanceIndex
    rw [if_neg hm,hc,hd,he]
  have hv : si (3*g) (3) = (3*g-1) := by simp (disch := omega) only [si,ite_eq_left,ite_eq_right,ite_true,ite_false] <;> omega
  have hw : linv (3*g) (3*g-1) = (2) := by simp (disch := omega) only [linv,ite_eq_left,ite_eq_right,ite_true,ite_false] <;> omega
  have hr : linv (3*g) (2) = (5) := by simp (disch := omega) only [linv,ite_eq_left,ite_eq_right,ite_true,ite_false] <;> omega
  unfold index
  rw [ht,hu,hv,hw,hr]
  simp (disch := omega) only [Chart511.Eidx,ite_eq_left,ite_eq_right,ite_true,ite_false] <;> omega

theorem edge2 (g : Nat) (hg : 4≤g) : index g (2) = Chart511.Eidx (3*g) (2) := by
  have ht : si (3*g) (2) = (3*g-2) := by simp (disch := omega) only [si,ite_eq_left,ite_eq_right,ite_true,ite_false] <;> omega
  have hm : (3*g-2)%3=1 := by omega
  have hc : codeB g (3*g-2) = (1) := by simp (disch := omega) only [codeB,ite_eq_left,ite_eq_right,ite_true,ite_false] <;> omega
  have hd : modOne ((1)+(g-2)) (g) = (g-1) := by simp (disch := omega) only [modOne,ite_eq_left,ite_eq_right,ite_true,ite_false] <;> omega
  have he : Period448.b g 2 (g-1) = (4) := by
    simp (disch := omega) only [Period448.b,ite_eq_left,ite_eq_right,ite_true,ite_false] <;> omega
  have hu : advanceIndex g (3*g-2) = (4) := by
    unfold advanceIndex
    rw [if_pos hm,hc,hd,he]
  have hv : si (3*g) (4) = (0) := by simp (disch := omega) only [si,ite_eq_left,ite_eq_right,ite_true,ite_false] <;> omega
  have hw : linv (3*g) (0) = (3) := by simp (disch := omega) only [linv,ite_eq_left,ite_eq_right,ite_true,ite_false] <;> omega
  have hr : linv (3*g) (3) = (6) := by simp (disch := omega) only [linv,ite_eq_left,ite_eq_right,ite_true,ite_false] <;> omega
  unfold index
  rw [ht,hu,hv,hw,hr]
  simp (disch := omega) only [Chart511.Eidx,ite_eq_left,ite_eq_right,ite_true,ite_false] <;> omega

theorem edge3 (g : Nat) (hg : 4≤g) : index g (3) = Chart511.Eidx (3*g) (3) := by
  have ht : si (3*g) (3) = (3*g-1) := by simp (disch := omega) only [si,ite_eq_left,ite_eq_right,ite_true,ite_false] <;> omega
  have hm : ¬ (3*g-1)%3=1 := by omega
  have hc : codeA g (3*g-1) = (g+1) := by simp (disch := omega) only [codeA,ite_eq_left,ite_eq_right,ite_true,ite_false] <;> omega
  have hd : modOne ((g+1)+(g-2)) (2*g+1) = (2*g-1) := by simp (disch := omega) only [modOne,ite_eq_left,ite_eq_right,ite_true,ite_false] <;> omega
  have he : Period448.a g 2 (2*g-1) = (6) := by
    simp (disch := omega) only [Period448.a,ite_eq_left,ite_eq_right,ite_true,ite_false] <;> omega
  have hu : advanceIndex g (3*g-1) = (6) := by
    unfold advanceIndex
    rw [if_neg hm,hc,hd,he]
  have hv : si (3*g) (6) = (2) := by simp (disch := omega) only [si,ite_eq_left,ite_eq_right,ite_true,ite_false] <;> omega
  have hw : linv (3*g) (2) = (5) := by simp (disch := omega) only [linv,ite_eq_left,ite_eq_right,ite_true,ite_false] <;> omega
  have hr : linv (3*g) (5) = (8) := by simp (disch := omega) only [linv,ite_eq_left,ite_eq_right,ite_true,ite_false] <;> omega
  unfold index
  rw [ht,hu,hv,hw,hr]
  simp (disch := omega) only [Chart511.Eidx,ite_eq_left,ite_eq_right,ite_true,ite_false] <;> omega

theorem edge4 (g : Nat) (hg : 4≤g) : index g (3*g-6) = Chart511.Eidx (3*g) (3*g-6) := by
  have ht : si (3*g) (3*g-6) = (3*g-10) := by simp (disch := omega) only [si,ite_eq_left,ite_eq_right,ite_true,ite_false] <;> omega
  have hm : ¬ (3*g-10)%3=1 := by omega
  have hc : codeA g (3*g-10) = (4) := by simp (disch := omega) only [codeA,ite_eq_left,ite_eq_right,ite_true,ite_false] <;> omega
  have hd : modOne ((4)+(g-2)) (2*g+1) = (g+2) := by simp (disch := omega) only [modOne,ite_eq_left,ite_eq_right,ite_true,ite_false] <;> omega
  have he : Period448.a g 2 (g+2) = (3*g-3) := by
    simp (disch := omega) only [Period448.a,ite_eq_left,ite_eq_right,ite_true,ite_false] <;> omega
  have hu : advanceIndex g (3*g-10) = (3*g-3) := by
    unfold advanceIndex
    rw [if_neg hm,hc,hd,he]
  have hv : si (3*g) (3*g-3) = (3*g-7) := by simp (disch := omega) only [si,ite_eq_left,ite_eq_right,ite_true,ite_false] <;> omega
  have hw : linv (3*g) (3*g-7) = (3*g-4) := by simp (disch := omega) only [linv,ite_eq_left,ite_eq_right,ite_true,ite_false] <;> omega
  have hr : linv (3*g) (3*g-4) = (3*g) := by simp (disch := omega) only [linv,ite_eq_left,ite_eq_right,ite_true,ite_false] <;> omega
  unfold index
  rw [ht,hu,hv,hw,hr]
  simp (disch := omega) only [Chart511.Eidx,ite_eq_left,ite_eq_right,ite_true,ite_false] <;> omega

theorem edge5 (g : Nat) (hg : 4≤g) : index g (3*g-5) = Chart511.Eidx (3*g) (3*g-5) := by
  have ht : si (3*g) (3*g-5) = (3*g-9) := by simp (disch := omega) only [si,ite_eq_left,ite_eq_right,ite_true,ite_false] <;> omega
  have hm : ¬ (3*g-9)%3=1 := by omega
  have hc : codeA g (3*g-9) = (g+4) := by simp (disch := omega) only [codeA,ite_eq_left,ite_eq_right,ite_true,ite_false] <;> omega
  have hd : modOne ((g+4)+(g-2)) (2*g+1) = (1) := by simp (disch := omega) only [modOne,ite_eq_left,ite_eq_right,ite_true,ite_false] <;> omega
  have he : Period448.a g 2 (1) = (3*g) := by
    simp (disch := omega) only [Period448.a,ite_eq_left,ite_eq_right,ite_true,ite_false] <;> omega
  have hu : advanceIndex g (3*g-9) = (3*g) := by
    unfold advanceIndex
    rw [if_neg hm,hc,hd,he]
  have hv : si (3*g) (3*g) = (3*g-5) := by simp (disch := omega) only [si,ite_eq_left,ite_eq_right,ite_true,ite_false] <;> omega
  have hw : linv (3*g) (3*g-5) = (3*g-2) := by simp (disch := omega) only [linv,ite_eq_left,ite_eq_right,ite_true,ite_false] <;> omega
  have hr : linv (3*g) (3*g-2) = (1) := by simp (disch := omega) only [linv,ite_eq_left,ite_eq_right,ite_true,ite_false] <;> omega
  unfold index
  rw [ht,hu,hv,hw,hr]
  simp (disch := omega) only [Chart511.Eidx,ite_eq_left,ite_eq_right,ite_true,ite_false] <;> omega

theorem edge6 (g : Nat) (hg : 4≤g) : index g (3*g-4) = Chart511.Eidx (3*g) (3*g-4) := by
  have ht : si (3*g) (3*g-4) = (3*g-8) := by simp (disch := omega) only [si,ite_eq_left,ite_eq_right,ite_true,ite_false] <;> omega
  have hm : (3*g-8)%3=1 := by omega
  have hc : codeB g (3*g-8) = (3) := by simp (disch := omega) only [codeB,ite_eq_left,ite_eq_right,ite_true,ite_false] <;> omega
  have hd : modOne ((3)+(g-2)) (g) = (1) := by simp (disch := omega) only [modOne,ite_eq_left,ite_eq_right,ite_true,ite_false] <;> omega
  have he : Period448.b g 2 (1) = (3*g-2) := by
    simp (disch := omega) only [Period448.b,ite_eq_left,ite_eq_right,ite_true,ite_false] <;> omega
  have hu : advanceIndex g (3*g-8) = (3*g-2) := by
    unfold advanceIndex
    rw [if_pos hm,hc,hd,he]
  have hv : si (3*g) (3*g-2) = (3*g-6) := by simp (disch := omega) only [si,ite_eq_left,ite_eq_right,ite_true,ite_false] <;> omega
  have hw : linv (3*g) (3*g-6) = (3*g-3) := by simp (disch := omega) only [linv,ite_eq_left,ite_eq_right,ite_true,ite_false] <;> omega
  have hr : linv (3*g) (3*g-3) = (3*g-1) := by simp (disch := omega) only [linv,ite_eq_left,ite_eq_right,ite_true,ite_false] <;> omega
  unfold index
  rw [ht,hu,hv,hw,hr]
  simp (disch := omega) only [Chart511.Eidx,ite_eq_left,ite_eq_right,ite_true,ite_false] <;> omega

theorem edge7 (g : Nat) (hg : 4≤g) : index g (3*g-3) = Chart511.Eidx (3*g) (3*g-3) := by
  have ht : si (3*g) (3*g-3) = (3*g-7) := by simp (disch := omega) only [si,ite_eq_left,ite_eq_right,ite_true,ite_false] <;> omega
  have hm : ¬ (3*g-7)%3=1 := by omega
  have hc : codeA g (3*g-7) = (3) := by simp (disch := omega) only [codeA,ite_eq_left,ite_eq_right,ite_true,ite_false] <;> omega
  have hd : modOne ((3)+(g-2)) (2*g+1) = (g+1) := by simp (disch := omega) only [modOne,ite_eq_left,ite_eq_right,ite_true,ite_false] <;> omega
  have he : Period448.a g 2 (g+1) = (3*g-1) := by
    simp (disch := omega) only [Period448.a,ite_eq_left,ite_eq_right,ite_true,ite_false] <;> omega
  have hu : advanceIndex g (3*g-7) = (3*g-1) := by
    unfold advanceIndex
    rw [if_neg hm,hc,hd,he]
  have hv : si (3*g) (3*g-1) = (3*g-4) := by simp (disch := omega) only [si,ite_eq_left,ite_eq_right,ite_true,ite_false] <;> omega
  have hw : linv (3*g) (3*g-4) = (3*g) := by simp (disch := omega) only [linv,ite_eq_left,ite_eq_right,ite_true,ite_false] <;> omega
  have hr : linv (3*g) (3*g) = (0) := by simp (disch := omega) only [linv,ite_eq_left,ite_eq_right,ite_true,ite_false] <;> omega
  unfold index
  rw [ht,hu,hv,hw,hr]
  simp (disch := omega) only [Chart511.Eidx,ite_eq_left,ite_eq_right,ite_true,ite_false] <;> omega

theorem edge8 (g : Nat) (hg : 4≤g) : index g (3*g-2) = Chart511.Eidx (3*g) (3*g-2) := by
  have ht : si (3*g) (3*g-2) = (3*g-6) := by simp (disch := omega) only [si,ite_eq_left,ite_eq_right,ite_true,ite_false] <;> omega
  have hm : ¬ (3*g-6)%3=1 := by omega
  have hc : codeA g (3*g-6) = (g+3) := by simp (disch := omega) only [codeA,ite_eq_left,ite_eq_right,ite_true,ite_false] <;> omega
  have hd : modOne ((g+3)+(g-2)) (2*g+1) = (0) := by simp (disch := omega) only [modOne,ite_eq_left,ite_eq_right,ite_true,ite_false] <;> omega
  have he : Period448.a g 2 (0) = (0) := by
    simp (disch := omega) only [Period448.a,ite_eq_left,ite_eq_right,ite_true,ite_false] <;> omega
  have hu : advanceIndex g (3*g-6) = (0) := by
    unfold advanceIndex
    rw [if_neg hm,hc,hd,he]
  have hv : si (3*g) (0) = (3*g) := by simp (disch := omega) only [si,ite_eq_left,ite_eq_right,ite_true,ite_false] <;> omega
  have hw : linv (3*g) (3*g) = (0) := by simp (disch := omega) only [linv,ite_eq_left,ite_eq_right,ite_true,ite_false] <;> omega
  have hr : linv (3*g) (0) = (3) := by simp (disch := omega) only [linv,ite_eq_left,ite_eq_right,ite_true,ite_false] <;> omega
  unfold index
  rw [ht,hu,hv,hw,hr]
  simp (disch := omega) only [Chart511.Eidx,ite_eq_left,ite_eq_right,ite_true,ite_false] <;> omega

theorem edge9 (g : Nat) (hg : 4≤g) : index g (3*g-1) = Chart511.Eidx (3*g) (3*g-1) := by
  have ht : si (3*g) (3*g-1) = (3*g-4) := by simp (disch := omega) only [si,ite_eq_left,ite_eq_right,ite_true,ite_false] <;> omega
  have hm : ¬ (3*g-4)%3=1 := by omega
  have hc : codeA g (3*g-4) = (2) := by simp (disch := omega) only [codeA,ite_eq_left,ite_eq_right,ite_true,ite_false] <;> omega
  have hd : modOne ((2)+(g-2)) (2*g+1) = (g) := by simp (disch := omega) only [modOne,ite_eq_left,ite_eq_right,ite_true,ite_false] <;> omega
  have he : Period448.a g 2 (g) = (2) := by
    simp (disch := omega) only [Period448.a,ite_eq_left,ite_eq_right,ite_true,ite_false] <;> omega
  have hu : advanceIndex g (3*g-4) = (2) := by
    unfold advanceIndex
    rw [if_neg hm,hc,hd,he]
  have hv : si (3*g) (2) = (3*g-2) := by simp (disch := omega) only [si,ite_eq_left,ite_eq_right,ite_true,ite_false] <;> omega
  have hw : linv (3*g) (3*g-2) = (1) := by simp (disch := omega) only [linv,ite_eq_left,ite_eq_right,ite_true,ite_false] <;> omega
  have hr : linv (3*g) (1) = (4) := by simp (disch := omega) only [linv,ite_eq_left,ite_eq_right,ite_true,ite_false] <;> omega
  unfold index
  rw [ht,hu,hv,hw,hr]
  simp (disch := omega) only [Chart511.Eidx,ite_eq_left,ite_eq_right,ite_true,ite_false] <;> omega

theorem edge10 (g : Nat) (hg : 4≤g) : index g (3*g) = Chart511.Eidx (3*g) (3*g) := by
  have ht : si (3*g) (3*g) = (3*g-5) := by simp (disch := omega) only [si,ite_eq_left,ite_eq_right,ite_true,ite_false] <;> omega
  have hm : (3*g-5)%3=1 := by omega
  have hc : codeB g (3*g-5) = (2) := by simp (disch := omega) only [codeB,ite_eq_left,ite_eq_right,ite_true,ite_false] <;> omega
  have hd : modOne ((2)+(g-2)) (g) = (0) := by simp (disch := omega) only [modOne,ite_eq_left,ite_eq_right,ite_true,ite_false] <;> omega
  have he : Period448.b g 2 (0) = (1) := by
    simp (disch := omega) only [Period448.b,ite_eq_left,ite_eq_right,ite_true,ite_false] <;> omega
  have hu : advanceIndex g (3*g-5) = (1) := by
    unfold advanceIndex
    rw [if_pos hm,hc,hd,he]
  have hv : si (3*g) (1) = (3*g-3) := by simp (disch := omega) only [si,ite_eq_left,ite_eq_right,ite_true,ite_false] <;> omega
  have hw : linv (3*g) (3*g-3) = (3*g-1) := by simp (disch := omega) only [linv,ite_eq_left,ite_eq_right,ite_true,ite_false] <;> omega
  have hr : linv (3*g) (3*g-1) = (2) := by simp (disch := omega) only [linv,ite_eq_left,ite_eq_right,ite_true,ite_false] <;> omega
  unfold index
  rw [ht,hu,hv,hw,hr]
  simp (disch := omega) only [Chart511.Eidx,ite_eq_left,ite_eq_right,ite_true,ite_false] <;> omega

theorem si_middle {D i : Nat} (hl : 4 ≤ i) (hh : i ≤ D - 2) :
    si D i = i-4 := by simp (disch := omega) only [si,ite_eq_left,ite_eq_right,ite_true,ite_false] <;> omega

theorem linv_middle {D i : Nat} (hD : 8≤D) (hi : i ≤ D - 5) :
    linv D i = i+3 := by unfold linv; split_ifs <;> omega

theorem interior_index (g j : Nat) (hg : 4≤g) (hl : 4≤j) (hu : j < 3*g-6) :
    index g j = Chart511.Eidx (3*g) j := by
  unfold index
  rw [Interior511.middle g j hg hl hu,Chart511.interior (by omega) hu]
  have hh := Nat.mod_lt j (by decide : 0<3)
  interval_cases hm : j%3 <;> simp only [hm,show (0:Nat) ≠ 1 by decide,
    show (1:Nat) ≠ 0 by decide,show (2:Nat) ≠ 0 by decide,show (2:Nat) ≠ 1 by decide,ite_true,ite_false]
  all_goals
    rw [si_middle (by omega) (by omega)]
    conv_lhs => arg 2; rw [linv_middle (by omega) (by omega)]
    rw [linv_middle (by omega) (by omega)]
    omega

theorem chart_eq (g j : Nat) (hg : 4≤g) (hj : j≤3*g) :
    index g j = Chart511.Eidx (3*g) j := by
  by_cases hm : 4 ≤ j ∧ j < 3*g-6
  · exact interior_index g j hg hm.1 hm.2
  · have h : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=3*g-6 ∨ j=3*g-5 ∨ j=3*g-4 ∨
        j=3*g-3 ∨ j=3*g-2 ∨ j=3*g-1 ∨ j=3*g := by omega
    rcases h with h|h|h|h|h|h|h|h|h|h|h
    · rw [h]; exact edge0 g hg
    · rw [h]; exact edge1 g hg
    · rw [h]; exact edge2 g hg
    · rw [h]; exact edge3 g hg
    · rw [h]; exact edge4 g hg
    · rw [h]; exact edge5 g hg
    · rw [h]; exact edge6 g hg
    · rw [h]; exact edge7 g hg
    · rw [h]; exact edge8 g hg
    · rw [h]; exact edge9 g hg
    · rw [h]; exact edge10 g hg

theorem walk_chart (g j : Nat) {α : Type} (p : List α) (hp : p.length=3*g+1)
    (hg : 4≤g) (hj : j≤3*g) :
    (FixedHeld447.walk p (PeriodTable464.E g))[j]? = p[Chart511.Eidx (3*g) j]? := by
  rw [index_get g j p hp hg hj,chart_eq g j hg hj]

#print axioms index_get
#print axioms chart_eq
#print axioms walk_chart
end DirectE513
