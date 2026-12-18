import Assembly448
open Function Period448 Geometry448 Assembly448 FixedHeld447
namespace Switch449

def hub (D i : Nat) : Nat :=
  if i=0 then D else if i=D then D-1 else if i=D-1 then 0 else i

def ring (D k i : Nat) : Nat := if i=D then D else (i+D-k%D)%D

def short (D : Nat) {α : Type} (p : List α) :=
  advance ((fun q => advance q 0)^[D-3] p) 2

theorem ring_bound (D k i : Nat) (hD : 0 < D) : ring D k i ≤ D := by
  unfold ring
  split
  · rfl
  · exact Nat.le_of_lt (Nat.mod_lt _ hD)

theorem short_len (D : Nat) {α : Type} (p : List α) :
    (short D p).length = p.length := by
  rw [short,advance_length,iterate0_len]

theorem long_factor (D i : Nat) (hD : 6 ≤ D) (hi : i ≤ D) :
    f D i = ring D 3 (hub D i) := by
  have hm : 3 % D = 3 := Nat.mod_eq_of_lt (by omega)
  by_cases h0 : i=0
  · subst i
    simp [f,hub,ring]
  by_cases hD' : i=D
  · subst i
    simp only [f,hub,ring,h0,ite_false,ite_true,hm]
    split_ifs <;> (try omega)
    symm
    rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  by_cases h1 : i=D-1
  · subst i
    simp [f,hub,ring,h0,hD',hm,Nat.mod_eq_of_lt (show D-3<D by omega)]; omega
  · simp [f,hub,ring,h0,hD',h1,hm]

theorem short_long_get (D j : Nat) {α : Type} (p : List α) (hp : p.length=D+1)
    (hD : 6 ≤ D) (hj : j ≤ D) :
    (short D p)[j]'(by rw [short_len,hp]; omega) =
      p[ring D 1 (f D j)]'(by rw [hp]; exact Nat.lt_succ_of_le (ring_bound _ _ _ (by omega))) := by
  have hleft (i : Nat) : left D 1 i = ring D 1 i := rfl
  let inv := List.ofFn (fun i : Fin (D+1) =>
    p[ring D 1 i]'(by rw [hp]; exact Nat.lt_succ_of_le (ring_bound _ _ _ (by omega))))
  have hInv : inv.length = D+1 := by simp [inv]
  have inv_advance : advance inv 0 = p := by
    apply List.ext_getElem (by rw [advance_length,hInv,hp])
    intro i hi1 hi2
    have hi : i ≤ D := by omega
    let k := if i=D then D else (i+1)%D
    have hk : k ≤ D := by
      unfold k
      split
      · rfl
      · exact Nat.le_of_lt (Nat.mod_lt _ (by omega))
    have he : left D 1 k = i := by
      have hm : 1%D=1 := Nat.mod_eq_of_lt (by omega)
      by_cases z : i=D
      · simp [k,z,left]
      unfold k
      rw [if_neg z]
      have hh : (i+1)%D < D := Nat.mod_lt _ (by omega)
      have hn : (i+1)%D ≠ D := by omega
      simp only [left,hn,ite_false,hm]
      rw [show (i+1)%D+D-1=(i+1)%D+(D-1) by omega, Nat.mod_add_mod]
      rw [show i+1+(D-1)=i+D by omega]
      simpa using Nat.mod_eq_of_lt (by omega : i<D)
    have e := step0 D inv hInv (by omega) k hk
    simp only [inv,List.getElem_ofFn,←hleft, he] at e
    exact e
  have eq : short D p = long D inv := by
    unfold short long
    rw [show D-2=(D-3)+1 by omega, Function.iterate_succ_apply, inv_advance]
  have e := long_get D j inv hInv hD hj
  calc
    _ = (long D inv)[j]'(by rw [long_len,hInv]; omega) := List.getElem_of_eq eq _
    _ = _ := by simpa only [inv,List.getElem_ofFn] using e

theorem rotate_seam (D i : Nat) {α : Type} (p : List α) (hp : p.length=D+1)
    (hD : 6 ≤ D) (hi : i ≤ D) :
    (advance p 2)[ring D 1 i]'(by
      rw [advance_length,hp]
      exact Nat.lt_succ_of_le (ring_bound _ _ _ (by omega))) =
    (p.rotate (D-1))[i]'(by rw [List.length_rotate,hp]; omega) := by
  rw [adv_get D 2 p hp (by omega) (by omega) _ (ring_bound _ _ _ (by omega)),
    List.getElem_rotate]
  congr 1
  have hx : ring D 1 i = if i=D then D else if i=0 then D-1 else i-1 := by
    unfold ring
    rw [Nat.mod_eq_of_lt (show 1<D by omega)]
    split_ifs <;>
      (first | rfl | (rw [Nat.mod_eq_of_lt (by omega)]; omega) |
        (rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega))
  rw [hx,hp]
  by_cases z : i=D
  · subst i
    simp only [ite_true, show ¬D < D-1 by omega, ite_false, Nat.sub_self, Nat.zero_add]
    rw [Nat.mod_eq_of_lt (show D-2<D+1 by omega),
      Nat.mod_eq_sub_mod (show D+1 ≤ D+(D-1) by omega),
      Nat.mod_eq_of_lt (show D+(D-1)-(D+1)<D+1 by omega)]
    omega
  by_cases z' : i=0
  · subst i
    simp only [z,ite_true,ite_false,lt_irrefl,Nat.zero_add]
    congr 1
    omega
  have hz : i-1 < D-1 := by omega
  simp only [z,z',hz,ite_false,ite_true]
  congr 1
  omega

theorem short_after_two (D : Nat) {α : Type} (p : List α) (hp : p.length=D+1)
    (hD : 6 ≤ D) :
    short D (advance p 2) = long D (p.rotate (D-1)) := by
  apply List.ext_getElem (by rw [short_len,advance_length,long_len,List.length_rotate])
  intro j hj1 hj2
  have hj : j ≤ D := by rw [short_len,advance_length,hp] at hj1; omega
  rw [short_long_get D j _ ((advance_length p 2).trans hp) hD hj]
  rw [long_get D j _ ((List.length_rotate p (D-1)).trans hp) hD hj]
  exact rotate_seam D _ p hp hD (f_range _ _ hD hj)

theorem period_pos (g r : Nat) (hg : 3 ≤ g) : 0 < period g r := by
  unfold period A B
  split_ifs <;> (first | omega | exact Nat.mul_pos (by omega) (by omega))

theorem single_switch_return (g r : Nat) {α : Type} (p : List α)
    (hp : p.length=3*g+r-2+1) (hg : 3 ≤ g) (hr : r < 3) :
    (((long (3*g+r-2))^[period g r-1])
      (short (3*g+r-2) (advance p 2))).rotate 2 = p := by
  have he : (period g r-1).succ=period g r := by have := period_pos g r hg; omega
  rw [short_after_two _ p hp (by omega), ← Function.iterate_succ_apply,
    he, long_return g r _ ((List.length_rotate _ _).trans hp) hg hr, List.rotate_rotate]
  rw [show 3*g+r-2-1+2=p.length by omega]
  simp

theorem short_raw (D : Nat) {α : Type} (p : List α) :
    short D p = walk p (List.replicate (D-3) 0 ++ [2]) := by
  unfold short
  rw [←raw_zeros]
  simp [walk,List.foldl_append]

theorem walk_append {α : Type} (p : List α) (a b : List Nat) :
    walk p (a ++ b) = walk (walk p a) b := by
  simp [walk,List.foldl_append]

theorem literal_single_switch (g r : Nat) {α : Type} (p : List α)
    (hp : p.length=3*g+r-2+1) (hg : 3 ≤ g) (hr : r < 3) :
    (walk p ([2] ++ (List.replicate (3*g+r-2-3) 0 ++ [2]) ++
      (List.replicate (period g r-1) (List.replicate (3*g+r-2-2) 0 ++ [2])).flatten)).rotate 2 = p := by
  rw [walk_append,walk_append,←short_raw,raw_repeated]
  simpa only [walk,List.foldl_cons,List.foldl_nil] using single_switch_return g r p hp hg hr

theorem offsets (D d : Nat) (hD : 6 ≤ D) (hd : d ≤ 2) : 0 < D+1-2 ∧ 2 < D+1-d := by
  omega

#print axioms literal_single_switch
#print axioms single_switch_return
#print axioms long_factor
#print axioms short_long_get
end Switch449
