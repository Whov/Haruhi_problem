import Defect464
namespace PeriodTable464
open Defect464 FixedHeld447 Function
set_option maxRecDepth 24000
set_option maxHeartbeats 3000000

def A (g : Nat) := repeated (longWord (3*g)) (g*(2*g+1)-2) ++ shortWord (3*g)
def B (g : Nat) := repeated (longWord (3*g)) (g-2) ++ shortWord (3*g)
def E (g : Nat) := A g ++ B g
def revE (g : Nat) := B g ++ A g

def indexed (t p : List Nat) := t.map fun i => p[i]?.getD 0

theorem tab (t p w : List Nat) (n : Nat) (hl : p.length = n)
    (ht : walk (List.range n) w = t) :
    walk p w = indexed t p := by
  have h : indexed (List.range n) p = p := by
    apply List.ext_getElem (by simp [indexed, hl])
    intro i hi hj
    simp [indexed,List.getElem?_eq_getElem hj]
  conv_lhs => rw [←h]
  rw [indexed, walk_map, ht]
  rfl

theorem walk_length (p : List Nat) (w : List Nat) : (walk p w).length = p.length := by
  induction w generalizing p with
  | nil => rfl
  | cons d ws ih =>
    change (walk (advance p d) ws).length = p.length
    rw [ih,advance_length]

theorem tab_iter (t p w : List Nat) (n k : Nat) (hl : p.length = n)
    (ht : walk (List.range n) w = t) :
    ((fun p => walk p w)^[k]) p = ((indexed t)^[k]) p := by
  induction k generalizing p with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    rw [←tab t p w n hl ht]
    exact ih _ ((walk_length p w).trans hl)

def data4 : List Nat := [7, 5, 6, 8, 10, 9, 12, 1, 11, 0, 3, 4, 2]
theorem table4 : walk (List.range 13) (E 4) = data4 := by decide +kernel
theorem pc4 : ((indexed data4)^[15]) (List.range 13) = List.range 13 := by decide +kernel
theorem period4 : walk (List.range 13) (repeated (E 4) 15) = List.range 13 := by
  rw [walk_repeated,tab_iter _ _ _ 13 _ (by simp) table4,pc4]
#print axioms period4

def data5 : List Nat := [7, 5, 6, 8, 10, 9, 11, 13, 12, 15, 1, 14, 0, 3, 4, 2]
theorem table5 : walk (List.range 16) (E 5) = data5 := by decide +kernel
theorem pc5 : ((indexed data5)^[30]) (List.range 16) = List.range 16 := by decide +kernel
theorem period5 : walk (List.range 16) (repeated (E 5) 30) = List.range 16 := by
  rw [walk_repeated,tab_iter _ _ _ 16 _ (by simp) table5,pc5]
#print axioms period5

def data6 : List Nat := [7, 5, 6, 8, 10, 9, 11, 13, 12, 14, 16, 15, 18, 1, 17, 0, 3, 4, 2]
theorem table6 : walk (List.range 19) (E 6) = data6 := by decide +kernel
theorem pc6 : ((indexed data6)^[19]) (List.range 19) = List.range 19 := by decide +kernel
theorem period6 : walk (List.range 19) (repeated (E 6) 19) = List.range 19 := by
  rw [walk_repeated,tab_iter _ _ _ 19 _ (by simp) table6,pc6]
#print axioms period6

def revData4 : List Nat := [6, 4, 8, 7, 9, 12, 10, 11, 0, 1, 2, 5, 3]
theorem revTable4 : walk (List.range 13) (revE 4) = revData4 := by decide +kernel
theorem revPc4 : ((indexed revData4)^[15]) (List.range 13) = List.range 13 := by decide +kernel
theorem revPeriod4 : walk (List.range 13) (repeated (revE 4) 15) = List.range 13 := by
  rw [walk_repeated,tab_iter _ _ _ 13 _ (by simp) revTable4,revPc4]
#print axioms revPeriod4
theorem ceiling_14_14 : (6827543-1 : ℕ)*74507 < 508699686456 ∧ 508699686456 ≤ 6827543*74507 ∧ 93884313611+6827543 = 93891141154 := by decide +kernel
theorem ceiling_14_13 : (6827548-1 : ℕ)*69175 < 472295565768 ∧ 472295565768 ≤ 6827548*69175 ∧ 93884313611+6827548 = 93891141159 := by decide +kernel

def revData5 : List Nat := [6, 4, 8, 7, 9, 11, 10, 12, 15, 13, 14, 0, 1, 2, 5, 3]
theorem revTable5 : walk (List.range 16) (revE 5) = revData5 := by decide +kernel
theorem revPc5 : ((indexed revData5)^[30]) (List.range 16) = List.range 16 := by decide +kernel
theorem revPeriod5 : walk (List.range 16) (repeated (revE 5) 30) = List.range 16 := by
  rw [walk_repeated,tab_iter _ _ _ 16 _ (by simp) revTable5,revPc5]
#print axioms revPeriod5
theorem ceiling_17_29 : (11810218897-1 : ℕ)*186127 < 2198200612582785 ∧ 2198200612582785 ≤ 11810218897*186127 ∧ 377917892352014+11810218897 = 377929702570911 := by decide +kernel
theorem ceiling_17_28 : (11810219523-1 : ℕ)*35941 < 424471099847931 ∧ 424471099847931 ≤ 11810219523*35941 ∧ 377917892352014+11810219523 = 377929702571537 := by decide +kernel

def revData6 : List Nat := [6, 4, 8, 7, 9, 11, 10, 12, 14, 13, 15, 18, 16, 17, 0, 1, 2, 5, 3]
theorem revTable6 : walk (List.range 19) (revE 6) = revData6 := by decide +kernel
theorem revPc6 : ((indexed revData6)^[19]) (List.range 19) = List.range 19 := by decide +kernel
theorem revPeriod6 : walk (List.range 19) (repeated (revE 6) 19) = List.range 19 := by
  rw [walk_repeated,tab_iter _ _ _ 19 _ (by simp) revTable6,revPc6]
#print axioms revPeriod6
theorem ceiling_20_18 : (39947889092427-1 : ℕ)*157597 < 6295667477299182300 ∧ 6295667477299182300 ≤ 39947889092427*157597 ∧ 2560949482291200017+39947889092427 = 2560989430180292444 := by decide +kernel
theorem ceiling_20_17 : (39947891397354-1 : ℕ)*446507 < 17837013144158157852 ∧ 17837013144158157852 ≤ 39947891397354*446507 ∧ 2560949482291200017+39947891397354 = 2560989430182597371 := by decide +kernel

def X (g : Nat) := repeated (longWord (3*g)) (g*(2*g+1)-3) ++ shortWord (3*g) ++ B g
def Ytail (g : Nat) := repeated (longWord (3*g)) (g-3) ++ shortWord (3*g)

theorem E_split (g : Nat) (hg : 3 ≤ g) : E g = longWord (3*g) ++ X g := by
  have h : 3 ≤ g*(2*g+1) := by nlinarith
  unfold E A X
  rw [show g*(2*g+1)-2 = (g*(2*g+1)-3)+1 by omega,repeated_succ]
  simp [List.append_assoc]

theorem B_split (g : Nat) (hg : 3 ≤ g) : B g = longWord (3*g) ++ Ytail g := by
  unfold B Ytail
  rw [show g-2 = (g-3)+1 by omega,repeated_succ]
  simp [List.append_assoc]

theorem first_at {α : Type} (g r : Nat) (p : List α)
    (hg : 3 ≤ g) (hp : p.length = 3*g+1)
    (h : walk (List.range (3*g+1)) (repeated (E g) (r+1)) = List.range (3*g+1)) :
    (walk p (suffixWord (3*g) ++ X g ++ repeated (E g) r)).rotate 2 = p := by
  have hl : (p.rotate (3*g-1)).length = 3*g+1 := by simp [hp]
  have hret := any_label_return (p.rotate (3*g-1)) (E g) (r+1) (by simpa [hl] using h)
  rw [E_split g hg] at hret ⊢
  exact defect_return (3*g) r p (X g) hp (by omega) hret

theorem second_at {α : Type} (g r : Nat) (p : List α)
    (hg : 3 ≤ g) (hp : p.length = 3*g+1)
    (h : walk (List.range (3*g+1)) (repeated (revE g) (r+1)) = List.range (3*g+1)) :
    (walk p (suffixWord (3*g) ++ Ytail g ++ repeated (E g) r ++ A g)).rotate 2 = p := by
  have hl : (p.rotate (3*g-1)).length = 3*g+1 := by simp [hp]
  have hret := any_label_return (p.rotate (3*g-1)) (revE g) (r+1) (by simpa [hl] using h)
  unfold revE at hret
  unfold E
  rw [B_split g hg] at hret ⊢
  exact second_defect_return (3*g) r p (A g) (Ytail g) hp (by omega) hret

#print axioms first_at
#print axioms second_at

theorem first4 {α : Type} (p : List α) (hp : p.length = 13) :
  (walk p (suffixWord 12 ++ X 4 ++ repeated (E 4) 14)).rotate 2 = p :=
  first_at 4 14 p (by decide) hp period4

theorem second4 {α : Type} (p : List α) (hp : p.length = 13) :
  (walk p (suffixWord 12 ++ Ytail 4 ++ repeated (E 4) 14 ++ A 4)).rotate 2 = p :=
  second_at 4 14 p (by decide) hp revPeriod4
#print axioms first4
#print axioms second4

theorem first5 {α : Type} (p : List α) (hp : p.length = 16) :
  (walk p (suffixWord 15 ++ X 5 ++ repeated (E 5) 29)).rotate 2 = p :=
  first_at 5 29 p (by decide) hp period5

theorem second5 {α : Type} (p : List α) (hp : p.length = 16) :
  (walk p (suffixWord 15 ++ Ytail 5 ++ repeated (E 5) 29 ++ A 5)).rotate 2 = p :=
  second_at 5 29 p (by decide) hp revPeriod5
#print axioms first5
#print axioms second5

theorem first6 {α : Type} (p : List α) (hp : p.length = 19) :
  (walk p (suffixWord 18 ++ X 6 ++ repeated (E 6) 18)).rotate 2 = p :=
  first_at 6 18 p (by decide) hp period6

theorem second6 {α : Type} (p : List α) (hp : p.length = 19) :
  (walk p (suffixWord 18 ++ Ytail 6 ++ repeated (E 6) 18 ++ A 6)).rotate 2 = p :=
  second_at 6 18 p (by decide) hp revPeriod6
#print axioms first6
#print axioms second6
end PeriodTable464
