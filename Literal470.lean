import CropTable465
namespace Literal470
open Defect464 FixedHeld447 PeriodTable464 CropTable465
set_option maxRecDepth 24000
set_option maxHeartbeats 3000000

theorem walk_len {α : Type} (p : List α) (xs : List Nat) :
    (walk p xs).length = p.length := by
  induction xs generalizing p with
  | nil => rfl
  | cons d xs ih =>
    change (walk (advance p d) xs).length = p.length
    rw [ih,advance_length]

def NoRepeat {α : Type} (p : List α) (raw : List Nat) : Prop :=
  ∀ a b u e c i j, b.head? = some u → raw = a ++ b ++ e::c →
    i < p.length-u → j < p.length-e →
    (walk p a).rotate i ≠ (walk (walk p a) b).rotate j

theorem lift_label {α : Type} (p : List α) (n : Nat) (hp : p.length=n) (ds : List Nat)
    (i j : Nat) (hc : (List.range n).rotate i = (walk (List.range n) ds).rotate j) :
    p.rotate i = (walk p ds).rotate j := by
  cases p with
  | nil =>
    have h := walk_len ([] : List α) ds
    have h' := List.length_eq_zero_iff.mp h
    simp [h']
  | cons v ps =>
    let a := v::ps
    let f := fun k : Nat => a[k]?.getD v
    have hmap : (List.range n).map f = a := by
      apply List.ext_getElem (by simp [a,hp])
      intro k h1 h2
      simp [f, List.getElem?_eq_getElem h2]
    change a.rotate i = (walk a ds).rotate j
    rw [←hmap]
    exact generic_witness f n ds i j hc

theorem reject {α : Type} {p : List α} {raw : List Nat} {n : Nat}
    (hp : p.length = n) (hn : NoRepeat p raw) {ds : List Nat} {u e i j : Nat}
    (hu : ds.head? = some u) (hi : i < n-u) (hj : j < n-e)
    (hc : (List.range n).rotate i = (walk (List.range n) ds).rotate j) :
    ¬ (ds ++ [e]) <:+: raw := by
  intro hf
  obtain ⟨a,c,hr⟩ := hf
  have hraw : raw = a ++ ds ++ e::c := by
    simpa only [List.append_assoc,List.singleton_append] using hr.symm
  apply hn a ds u e c i j hu hraw (hp ▸ hi) (hp ▸ hj)
  exact lift_label (walk p a) n ((walk_len p a).trans hp) ds i j hc

theorem pure4 {α : Type} {p : List α} {raw : List Nat} (h : p.length = 13)
    (hn : NoRepeat p raw) {e : Nat} (he : e≤2) :
    ¬ (repeated (E 4) 15 ++ [e]) <:+: raw := by
  apply reject h hn (ds := repeated (E 4) 15) (u := 0) (i := 0) (j := 0)
  · rfl
  · decide
  · omega
  · simpa using period4.symm

theorem mixed4 {α : Type} {p : List α} {raw : List Nat} (h : p.length = 13)
    (hn : NoRepeat p raw) {e : Nat} (he : e≤2) :
    ¬ (CropTable465.crop 4 15 ++ [e]) <:+: raw := by
  apply reject h hn (ds := CropTable465.crop 4 15) (u := 2) (i := 9) (j := 0)
  · rfl
  · decide
  · omega
  · simpa using witness4.symm

theorem leftY4 {α : Type} {p : List α} {raw : List Nat} (h : p.length = 13)
    (hn : NoRepeat p raw) :
    ¬ (yc 4 15 ++ [2]) <:+: raw := by
  apply reject h hn (ds := yc 4 15) (u := 0) (i := 11) (j := 0)
  · rfl
  · decide
  · decide
  · simpa using yleft4.symm

theorem longX4 {α : Type} {p : List α} {raw : List Nat} (h : p.length = 13)
    (hn : NoRepeat p raw) {e : Nat} (he : e≤2) :
    ¬ ((suffixWord 12 ++ X 4 ++ repeated (E 4) 14) ++ [e]) <:+: raw := by
  apply reject h hn (u := 2) (i := 0) (j := 2)
  · rfl
  · decide
  · omega
  · simpa using (first4 (List.range 13) (by simp)).symm

theorem seqX4 {α : Type} {p : List α} {raw : List Nat} (h : p.length = 13)
    (hn : NoRepeat p raw) {e : Nat} (he : e≤2) :
    ¬ (repeated (gapWord 4 15 (X 4)) 36 ++ [e]) <:+: raw := by
  apply reject h hn (u := 0) (i := 0) (j := 0)
  · rfl
  · decide
  · omega
  · simp [homX4]

theorem seqY4 {α : Type} {p : List α} {raw : List Nat} (h : p.length = 13)
    (hn : NoRepeat p raw) {e : Nat} (he : e≤2) :
    ¬ (repeated (gapWord 4 15 (Y 4)) 12 ++ [e]) <:+: raw := by
  apply reject h hn (u := 0) (i := 0) (j := 0)
  · rfl
  · decide
  · omega
  · simp [homY4]

theorem pure5 {α : Type} {p : List α} {raw : List Nat} (h : p.length = 16)
    (hn : NoRepeat p raw) {e : Nat} (he : e≤2) :
    ¬ (repeated (E 5) 30 ++ [e]) <:+: raw := by
  apply reject h hn (ds := repeated (E 5) 30) (u := 0) (i := 0) (j := 0)
  · rfl
  · decide
  · omega
  · simpa using period5.symm

theorem mixed5 {α : Type} {p : List α} {raw : List Nat} (h : p.length = 16)
    (hn : NoRepeat p raw) {e : Nat} (he : e≤2) :
    ¬ (CropTable465.crop 5 30 ++ [e]) <:+: raw := by
  apply reject h hn (ds := CropTable465.crop 5 30) (u := 2) (i := 12) (j := 0)
  · rfl
  · decide
  · omega
  · simpa using witness5.symm

theorem leftY5 {α : Type} {p : List α} {raw : List Nat} (h : p.length = 16)
    (hn : NoRepeat p raw) :
    ¬ (yc 5 30 ++ [2]) <:+: raw := by
  apply reject h hn (ds := yc 5 30) (u := 0) (i := 14) (j := 0)
  · rfl
  · decide
  · decide
  · simpa using yleft5.symm

theorem longX5 {α : Type} {p : List α} {raw : List Nat} (h : p.length = 16)
    (hn : NoRepeat p raw) {e : Nat} (he : e≤2) :
    ¬ ((suffixWord 15 ++ X 5 ++ repeated (E 5) 29) ++ [e]) <:+: raw := by
  apply reject h hn (u := 2) (i := 0) (j := 2)
  · rfl
  · decide
  · omega
  · simpa using (first5 (List.range 16) (by simp)).symm

theorem seqX5 {α : Type} {p : List α} {raw : List Nat} (h : p.length = 16)
    (hn : NoRepeat p raw) {e : Nat} (he : e≤2) :
    ¬ (repeated (gapWord 5 30 (X 5)) 55 ++ [e]) <:+: raw := by
  apply reject h hn (u := 0) (i := 0) (j := 0)
  · rfl
  · decide
  · omega
  · simp [homX5]

theorem seqY5 {α : Type} {p : List α} {raw : List Nat} (h : p.length = 16)
    (hn : NoRepeat p raw) {e : Nat} (he : e≤2) :
    ¬ (repeated (gapWord 5 30 (Y 5)) 15 ++ [e]) <:+: raw := by
  apply reject h hn (u := 0) (i := 0) (j := 0)
  · rfl
  · decide
  · omega
  · simp [homY5]

theorem pure6 {α : Type} {p : List α} {raw : List Nat} (h : p.length = 19)
    (hn : NoRepeat p raw) {e : Nat} (he : e≤2) :
    ¬ (repeated (E 6) 19 ++ [e]) <:+: raw := by
  apply reject h hn (ds := repeated (E 6) 19) (u := 0) (i := 0) (j := 0)
  · rfl
  · decide
  · omega
  · simpa using period6.symm

theorem mixed6 {α : Type} {p : List α} {raw : List Nat} (h : p.length = 19)
    (hn : NoRepeat p raw) {e : Nat} (he : e≤2) :
    ¬ (CropTable465.crop 6 19 ++ [e]) <:+: raw := by
  apply reject h hn (ds := CropTable465.crop 6 19) (u := 2) (i := 15) (j := 0)
  · rfl
  · decide
  · omega
  · simpa using witness6.symm

theorem leftY6 {α : Type} {p : List α} {raw : List Nat} (h : p.length = 19)
    (hn : NoRepeat p raw) :
    ¬ (yc 6 19 ++ [2]) <:+: raw := by
  apply reject h hn (ds := yc 6 19) (u := 0) (i := 17) (j := 0)
  · rfl
  · decide
  · decide
  · simpa using yleft6.symm

theorem longX6 {α : Type} {p : List α} {raw : List Nat} (h : p.length = 19)
    (hn : NoRepeat p raw) {e : Nat} (he : e≤2) :
    ¬ ((suffixWord 18 ++ X 6 ++ repeated (E 6) 18) ++ [e]) <:+: raw := by
  apply reject h hn (u := 2) (i := 0) (j := 2)
  · rfl
  · decide
  · omega
  · simpa using (first6 (List.range 19) (by simp)).symm

theorem seqX6 {α : Type} {p : List α} {raw : List Nat} (h : p.length = 19)
    (hn : NoRepeat p raw) {e : Nat} (he : e≤2) :
    ¬ (repeated (gapWord 6 19 (X 6)) 78 ++ [e]) <:+: raw := by
  apply reject h hn (u := 0) (i := 0) (j := 0)
  · rfl
  · decide
  · omega
  · simp [homX6]

theorem seqY6 {α : Type} {p : List α} {raw : List Nat} (h : p.length = 19)
    (hn : NoRepeat p raw) {e : Nat} (he : e≤2) :
    ¬ (repeated (gapWord 6 19 (Y 6)) 18 ++ [e]) <:+: raw := by
  apply reject h hn (u := 0) (i := 0) (j := 0)
  · rfl
  · decide
  · omega
  · simp [homY6]


theorem rep_tail (w : List Nat) (j : Nat) :
    repeated w (j+1) = repeated w j ++ w := by
  simp [repeated,List.replicate_succ']

def xLead (g : Nat) := repeated (longWord (3*g)) (g*(2*g+1)-4) ++ List.replicate (3*g-2) 0
def yLead (g : Nat) := repeated (longWord (3*g)) (g*(2*g+1)-3) ++ List.replicate (3*g-3) 0

theorem x_piece (g : Nat) (hg : 4 ≤ g) :
    X g = xLead g ++ pre g := by
  have hp : 4 ≤ g*(2*g+1) := le_trans hg (Nat.le_mul_of_pos_right _ (by omega))
  unfold X xLead pre
  rw [show g*(2*g+1)-3 = (g*(2*g+1)-4)+1 by omega, rep_tail]
  simp [longWord,suffixWord,List.append_assoc]

theorem y_piece (g : Nat) (hg : 4 ≤ g) :
    Y g = yLead g ++ yp g := by
  have hp : 4 ≤ g*(2*g+1) := le_trans hg (Nat.le_mul_of_pos_right _ (by omega))
  unfold Y A yLead yp
  rw [show g*(2*g+1)-2 = (g*(2*g+1)-3)+1 by omega, rep_tail]
  simp only [longWord,suffixWord]
  rw [show 3*g-2 = (3*g-3)+1 by omega,
    List.replicate_succ']
  simp [List.append_assoc]

theorem e_piece (g : Nat) :
    E g = ye g ++ [2] := by
  simp [E,B,ye,shortWord,List.append_assoc]

theorem mixed_infix (g r e : Nat) (hg : 4 ≤ g) :
    (CropTable465.crop g r ++ [e]) <:+: (X g ++ repeated (E g) (r-2) ++ Y g ++ [e]) := by
  refine ⟨xLead g,[],?_⟩
  rw [x_piece g hg]
  simp [CropTable465.crop,post,Y,List.append_assoc]

theorem leftY_infix (g r : Nat) (hg : 4 ≤ g) (hr : 2 ≤ r) :
    (yc g r ++ [2]) <:+: (Y g ++ repeated (E g) (r-1)) := by
  refine ⟨yLead g,[],?_⟩
  rw [y_piece g hg,show r-1 = (r-2)+1 by omega,rep_tail,e_piece]
  simp [yc,List.append_assoc]
  rw [← e_piece g]


theorem no_Y_overlong4 {α : Type} {p : List α} {raw : List Nat}
    (h : p.length = 13) (hn : NoRepeat p raw) :
    ¬ (Y 4 ++ repeated (E 4) 14) <:+: raw := by
  intro hi
  exact leftY4 h hn ((leftY_infix 4 15 (by decide) (by decide)).trans hi)

theorem no_XY_longest4 {α : Type} {p : List α} {raw : List Nat}
    (h : p.length = 13) (hn : NoRepeat p raw) {e : Nat} (he : e≤2) :
    ¬ (X 4 ++ repeated (E 4) 13 ++ Y 4 ++ [e]) <:+: raw := by
  intro hi
  exact mixed4 h hn he ((mixed_infix 4 15 e (by decide)).trans hi)

theorem no_Y_overlong5 {α : Type} {p : List α} {raw : List Nat}
    (h : p.length = 16) (hn : NoRepeat p raw) :
    ¬ (Y 5 ++ repeated (E 5) 29) <:+: raw := by
  intro hi
  exact leftY5 h hn ((leftY_infix 5 30 (by decide) (by decide)).trans hi)

theorem no_XY_longest5 {α : Type} {p : List α} {raw : List Nat}
    (h : p.length = 16) (hn : NoRepeat p raw) {e : Nat} (he : e≤2) :
    ¬ (X 5 ++ repeated (E 5) 28 ++ Y 5 ++ [e]) <:+: raw := by
  intro hi
  exact mixed5 h hn he ((mixed_infix 5 30 e (by decide)).trans hi)

theorem no_Y_overlong6 {α : Type} {p : List α} {raw : List Nat}
    (h : p.length = 19) (hn : NoRepeat p raw) :
    ¬ (Y 6 ++ repeated (E 6) 18) <:+: raw := by
  intro hi
  exact leftY6 h hn ((leftY_infix 6 19 (by decide) (by decide)).trans hi)

theorem no_XY_longest6 {α : Type} {p : List α} {raw : List Nat}
    (h : p.length = 19) (hn : NoRepeat p raw) {e : Nat} (he : e≤2) :
    ¬ (X 6 ++ repeated (E 6) 17 ++ Y 6 ++ [e]) <:+: raw := by
  intro hi
  exact mixed6 h hn he ((mixed_infix 6 19 e (by decide)).trans hi)

#print axioms no_Y_overlong5
#print axioms no_XY_longest5
#print axioms no_Y_overlong6
#print axioms no_XY_longest6
#print axioms mixed_infix
#print axioms leftY_infix
#print axioms reject
#print axioms pure5
#print axioms longX5
#print axioms leftY5
#print axioms mixed5
#print axioms seqX5
#print axioms seqY5
#print axioms pure6
#print axioms longX6
#print axioms leftY6
#print axioms mixed6
#print axioms seqX6
#print axioms seqY6
end Literal470
