import PeriodTable464
namespace CropTable465
open Defect464 FixedHeld447 PeriodTable464
set_option maxRecDepth 24000
set_option maxHeartbeats 3000000

def pre (g : ℕ) := suffixWord (3*g) ++ B g
def post (g : ℕ) := A g ++ Ytail g
def crop (g r : ℕ) := pre g ++ repeated (E g) (r-2) ++ post g

theorem use_tables (g r n : ℕ) (t1 t2 t3 : List ℕ)
    (h1 : walk (List.range n) (pre g) = t1)
    (h2 : walk (List.range n) (E g) = t2)
    (h3 : walk (List.range n) (post g) = t3)
    (hl1 : t1.length = n)
    (hl2 : (((indexed t2)^[r-2]) t1).length = n) :
    walk (List.range n) (crop g r) = indexed t3 (((indexed t2)^[r-2]) t1) := by
  unfold crop
  rw [walk_app,walk_app,h1,walk_repeated,tab_iter t2 t1 (E g) n _ hl1 h2,tab t3 _ (post g) n hl2 h3]

def preData4 : List ℕ := [0, 11, 12, 1, 3, 2, 4, 6, 5, 7, 10, 9, 8]
def postData4 : List ℕ := [10, 8, 9, 12, 1, 11, 0, 3, 2, 4, 5, 7, 6]
theorem preCheck4 : walk (List.range 13) (pre 4) = preData4 := by decide +kernel
theorem postCheck4 : walk (List.range 13) (post 4) = postData4 := by decide +kernel
theorem witness4 : walk (List.range 13) (crop 4 15) = (List.range 13).rotate 9 := by
  rw [use_tables 4 15 13 preData4 data4 postData4 preCheck4 table4 postCheck4 (by decide +kernel) (by decide +kernel)]
  decide +kernel
theorem literal4 {α : Type} (f : ℕ → α) :
    ((List.range 13).map f).rotate 9 = walk ((List.range 13).map f) (crop 4 15) := by
  simpa using generic_witness f 13 (crop 4 15) 9 0 (by simpa using witness4.symm)
#print axioms literal4

def preData5 : List ℕ := [0, 14, 15, 1, 3, 2, 4, 6, 5, 7, 9, 8, 10, 13, 12, 11]
def postData5 : List ℕ := [10, 8, 9, 11, 13, 12, 15, 1, 14, 0, 3, 2, 4, 5, 7, 6]
theorem preCheck5 : walk (List.range 16) (pre 5) = preData5 := by decide +kernel
theorem postCheck5 : walk (List.range 16) (post 5) = postData5 := by decide +kernel
theorem witness5 : walk (List.range 16) (crop 5 30) = (List.range 16).rotate 12 := by
  rw [use_tables 5 30 16 preData5 data5 postData5 preCheck5 table5 postCheck5 (by decide +kernel) (by decide +kernel)]
  decide +kernel
theorem literal5 {α : Type} (f : ℕ → α) :
    ((List.range 16).map f).rotate 12 = walk ((List.range 16).map f) (crop 5 30) := by
  simpa using generic_witness f 16 (crop 5 30) 12 0 (by simpa using witness5.symm)
#print axioms literal5

def preData6 : List ℕ := [0, 17, 18, 1, 3, 2, 4, 6, 5, 7, 9, 8, 10, 12, 11, 13, 16, 15, 14]
def postData6 : List ℕ := [10, 8, 9, 11, 13, 12, 14, 16, 15, 18, 1, 17, 0, 3, 2, 4, 5, 7, 6]
theorem preCheck6 : walk (List.range 19) (pre 6) = preData6 := by decide +kernel
theorem postCheck6 : walk (List.range 19) (post 6) = postData6 := by decide +kernel
theorem witness6 : walk (List.range 19) (crop 6 19) = (List.range 19).rotate 15 := by
  rw [use_tables 6 19 19 preData6 data6 postData6 preCheck6 table6 postCheck6 (by decide +kernel) (by decide +kernel)]
  decide +kernel
theorem literal6 {α : Type} (f : ℕ → α) :
    ((List.range 19).map f).rotate 15 = walk ((List.range 19).map f) (crop 6 19) := by
  simpa using generic_witness f 19 (crop 6 19) 15 0 (by simpa using witness6.symm)
#print axioms literal6


def Y (g : ℕ) := A g ++ Ytail g
def gapWord (g r : ℕ) (defect : List ℕ) := repeated (E g) (r-2) ++ defect

theorem gap_table (g r n : ℕ) (defect t e : List ℕ)
    (h1 : walk (List.range n) (E g) = e)
    (h2 : walk (List.range n) defect = t)
    (hL : (((indexed e)^[r-2]) (List.range n)).length = n) :
    walk (List.range n) (gapWord g r defect) =
      indexed t (((indexed e)^[r-2]) (List.range n)) := by
  unfold gapWord
  rw [walk_app,walk_repeated,tab_iter _ _ _ n _ (by simp) h1,tab _ _ _ n hL h2]

def dataX4 : List ℕ := [10, 8, 9, 12, 1, 11, 0, 4, 2, 3, 6, 7, 5]
theorem checkX4 : walk (List.range 13) (X 4) = dataX4 := by decide +kernel
def gapX4 : List ℕ := [11, 10, 1, 2, 0, 3, 5, 8, 6, 4, 12, 9, 7]
theorem gapCheckX4 : walk (List.range 13) (gapWord 4 15 (X 4)) = gapX4 := by
  rw [gap_table 4 15 13 (X 4) dataX4 data4 table4 checkX4 (by decide +kernel)]
  decide +kernel
theorem homX4 : walk (List.range 13) (repeated (gapWord 4 15 (X 4)) 36) = List.range 13 := by
  rw [walk_repeated,tab_iter _ _ _ 13 _ (by simp) gapCheckX4]
  decide +kernel
#print axioms homX4

def dataY4 : List ℕ := [10, 8, 9, 12, 1, 11, 0, 3, 2, 4, 5, 7, 6]
theorem checkY4 : walk (List.range 13) (Y 4) = dataY4 := by decide +kernel
def gapY4 : List ℕ := [11, 10, 1, 2, 0, 3, 5, 4, 6, 8, 7, 9, 12]
theorem gapCheckY4 : walk (List.range 13) (gapWord 4 15 (Y 4)) = gapY4 := by
  rw [gap_table 4 15 13 (Y 4) dataY4 data4 table4 checkY4 (by decide +kernel)]
  decide +kernel
theorem homY4 : walk (List.range 13) (repeated (gapWord 4 15 (Y 4)) 12) = List.range 13 := by
  rw [walk_repeated,tab_iter _ _ _ 13 _ (by simp) gapCheckY4]
  decide +kernel
#print axioms homY4
theorem conditionalCeil4 : (6827543-1 : ℕ)*4241567 < 28959478007304 ∧ 28959478007304 ≤ 6827543*4241567 ∧ 93884313611+6827543 = 93891141154 := by decide +kernel

def dataX5 : List ℕ := [10, 8, 9, 11, 13, 12, 15, 1, 14, 0, 4, 2, 3, 6, 7, 5]
theorem checkX5 : walk (List.range 16) (X 5) = dataX5 := by decide +kernel
def gapX5 : List ℕ := [14, 13, 1, 2, 0, 3, 5, 4, 6, 8, 11, 9, 7, 15, 12, 10]
theorem gapCheckX5 : walk (List.range 16) (gapWord 5 30 (X 5)) = gapX5 := by
  rw [gap_table 5 30 16 (X 5) dataX5 data5 table5 checkX5 (by decide +kernel)]
  decide +kernel
theorem homX5 : walk (List.range 16) (repeated (gapWord 5 30 (X 5)) 55) = List.range 16 := by
  rw [walk_repeated,tab_iter _ _ _ 16 _ (by simp) gapCheckX5]
  decide +kernel
#print axioms homX5

def dataY5 : List ℕ := [10, 8, 9, 11, 13, 12, 15, 1, 14, 0, 3, 2, 4, 5, 7, 6]
theorem checkY5 : walk (List.range 16) (Y 5) = dataY5 := by decide +kernel
def gapY5 : List ℕ := [14, 13, 1, 2, 0, 3, 5, 4, 6, 8, 7, 9, 11, 10, 12, 15]
theorem gapCheckY5 : walk (List.range 16) (gapWord 5 30 (Y 5)) = gapY5 := by
  rw [gap_table 5 30 16 (Y 5) dataY5 data5 table5 checkY5 (by decide +kernel)]
  decide +kernel
theorem homY5 : walk (List.range 16) (repeated (gapWord 5 30 (Y 5)) 15) = List.range 16 := by
  rw [walk_repeated,tab_iter _ _ _ 16 _ (by simp) gapCheckY5]
  decide +kernel
#print axioms homY5
theorem conditionalCeil5 : (11810218905-1 : ℕ)*14697611 < 173582003280696885 ∧ 173582003280696885 ≤ 11810218905*14697611 ∧ 377917892352014+11810218905 = 377929702570919 := by decide +kernel

def dataX6 : List ℕ := [10, 8, 9, 11, 13, 12, 14, 16, 15, 18, 1, 17, 0, 4, 2, 3, 6, 7, 5]
theorem checkX6 : walk (List.range 19) (X 6) = dataX6 := by decide +kernel
def gapX6 : List ℕ := [17, 16, 1, 2, 0, 3, 5, 4, 6, 8, 7, 9, 11, 14, 12, 10, 18, 15, 13]
theorem gapCheckX6 : walk (List.range 19) (gapWord 6 19 (X 6)) = gapX6 := by
  rw [gap_table 6 19 19 (X 6) dataX6 data6 table6 checkX6 (by decide +kernel)]
  decide +kernel
theorem homX6 : walk (List.range 19) (repeated (gapWord 6 19 (X 6)) 78) = List.range 19 := by
  rw [walk_repeated,tab_iter _ _ _ 19 _ (by simp) gapCheckX6]
  decide +kernel
#print axioms homX6

def dataY6 : List ℕ := [10, 8, 9, 11, 13, 12, 14, 16, 15, 18, 1, 17, 0, 3, 2, 4, 5, 7, 6]
theorem checkY6 : walk (List.range 19) (Y 6) = dataY6 := by decide +kernel
def gapY6 : List ℕ := [17, 16, 1, 2, 0, 3, 5, 4, 6, 8, 7, 9, 11, 10, 12, 14, 13, 15, 18]
theorem gapCheckY6 : walk (List.range 19) (gapWord 6 19 (Y 6)) = gapY6 := by
  rw [gap_table 6 19 19 (Y 6) dataY6 data6 table6 checkY6 (by decide +kernel)]
  decide +kernel
theorem homY6 : walk (List.range 19) (repeated (gapWord 6 19 (Y 6)) 18) = List.range 19 := by
  rw [walk_repeated,tab_iter _ _ _ 19 _ (by simp) gapCheckY6]
  decide +kernel
#print axioms homY6
theorem conditionalCeil6 : (39947889113170-1 : ℕ)*2611409 < 104320277161131738708 ∧ 104320277161131738708 ≤ 39947889113170*2611409 ∧ 2560949482291200017+39947889113170 = 2560989430180313187 := by decide +kernel


def yp (g : ℕ) := [0] ++ suffixWord (3*g) ++ Ytail g
def ye (g : ℕ) := A g ++ repeated (longWord (3*g)) (g-2) ++ List.replicate (3*g-3) 0
def yc (g r : ℕ) := yp g ++ repeated (E g) (r-2) ++ ye g

theorem yc_table (g r n : ℕ) (t1 t2 t3 : List ℕ)
    (h1 : walk (List.range n) (yp g) = t1)
    (h2 : walk (List.range n) (E g) = t2)
    (h3 : walk (List.range n) (ye g) = t3)
    (hl1 : t1.length = n)
    (hl2 : (((indexed t2)^[r-2]) t1).length = n) :
    walk (List.range n) (yc g r) = indexed t3 (((indexed t2)^[r-2]) t1) := by
  unfold yc
  rw [walk_app,walk_app,h1,walk_repeated,tab_iter t2 t1 (E g) n _ hl1 h2,tab t3 _ (ye g) n hl2 h3]

def ypData4 : List ℕ := [4, 2, 3, 5, 7, 6, 8, 11, 9, 10, 0, 1, 12]
def yeData4 : List ℕ := [5, 6, 8, 10, 9, 12, 1, 11, 0, 3, 2, 4, 7]
theorem ypCheck4 : walk (List.range 13) (yp 4) = ypData4 := by decide +kernel
theorem yeCheck4 : walk (List.range 13) (ye 4) = yeData4 := by decide +kernel
theorem yleft4 : walk (List.range 13) (yc 4 15) = (List.range 13).rotate 11 := by
  rw [yc_table 4 15 13 ypData4 data4 yeData4 ypCheck4 table4 yeCheck4 (by decide +kernel) (by decide +kernel)]
  decide +kernel
#print axioms yleft4

def ypData5 : List ℕ := [4, 2, 3, 5, 7, 6, 8, 10, 9, 11, 14, 12, 13, 0, 1, 15]
def yeData5 : List ℕ := [5, 6, 8, 10, 9, 11, 13, 12, 15, 1, 14, 0, 3, 2, 4, 7]
theorem ypCheck5 : walk (List.range 16) (yp 5) = ypData5 := by decide +kernel
theorem yeCheck5 : walk (List.range 16) (ye 5) = yeData5 := by decide +kernel
theorem yleft5 : walk (List.range 16) (yc 5 30) = (List.range 16).rotate 14 := by
  rw [yc_table 5 30 16 ypData5 data5 yeData5 ypCheck5 table5 yeCheck5 (by decide +kernel) (by decide +kernel)]
  decide +kernel
#print axioms yleft5

def ypData6 : List ℕ := [4, 2, 3, 5, 7, 6, 8, 10, 9, 11, 13, 12, 14, 17, 15, 16, 0, 1, 18]
def yeData6 : List ℕ := [5, 6, 8, 10, 9, 11, 13, 12, 14, 16, 15, 18, 1, 17, 0, 3, 2, 4, 7]
theorem ypCheck6 : walk (List.range 19) (yp 6) = ypData6 := by decide +kernel
theorem yeCheck6 : walk (List.range 19) (ye 6) = yeData6 := by decide +kernel
theorem yleft6 : walk (List.range 19) (yc 6 19) = (List.range 19).rotate 17 := by
  rw [yc_table 6 19 19 ypData6 data6 yeData6 ypCheck6 table6 yeCheck6 (by decide +kernel) (by decide +kernel)]
  decide +kernel
#print axioms yleft6
end CropTable465
