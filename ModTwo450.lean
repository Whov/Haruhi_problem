import Switch449
open Function Period448 Switch449 Geometry448 Assembly448 FixedHeld447
namespace ModTwo450

def w (g i : Nat) := (f (3*g))^[g] (ring (3*g) 1 i)

theorem fA (g k : Nat) (hg : 3 ≤ g) (hk : k<2*g+1) :
    (f (3*g))^[g] (a g 2 k) = a g 2 ((k+g)%(2*g+1)) := by
  have e : A g 2=2*g+1 := by simp [A]
  have hi : k < A g 2 := by omega
  have he : 3*g+2-2=3*g := by omega
  have p := phase (N:=A g 2) (by omega)
    (fun j hj => a_step g 2 j hg (by omega) hj) g k hi
  simpa only [he,e] using p

theorem fB (g k : Nat) (hg : 3 ≤ g) (hk : k<g) :
    (f (3*g))^[g] (b g 2 k) = b g 2 k := by
  have hi : k < B g 2 := by simpa [B] using hk
  have p := phase (N:=B g 2) (by simp [B]; omega)
    (fun j hj => b_step g 2 j hg (by omega) hj) g k hi
  rw [show 3*g+2-2=3*g by omega, show B g 2=g by simp [B]] at p
  rw [Nat.add_mod_right, Nat.mod_eq_of_lt hk] at p
  exact p

theorem w_hub (g : Nat) (hg : 3 ≤ g) : w g (3*g) = 3*g-1 := by
  unfold w
  simp only [ring,ite_true]
  have eq := congrArg ((f (3*g))^[g]) (show 3*g=a g 2 1 by simp [a])
  rw [eq, fA g 1 hg (by omega)]
  rw [Nat.mod_eq_of_lt (by omega)]
  simp [a]; split_ifs <;> omega

theorem w_zero (g : Nat) (hg : 3 ≤ g) : w g 0 = 0 := by
  unfold w
  have h : 0 ≠ 3*g := by omega
  rw [show ring (3*g) 1 0=3*g-1 by
    simp [ring,h,Nat.mod_eq_of_lt (show 1<3*g by omega), Nat.mod_eq_of_lt (show 3*g-1<3*g by omega)] <;> omega]
  rw [show 3*g-1=a g 2 (g+1) by
    simp [a]; (try split_ifs) <;> omega, fA g (g+1) hg (by omega)]
  rw [show g+1+g=2*g+1 by omega,Nat.mod_self]
  simp [a]

theorem ring1_interior (D i : Nat) (hi : 0 < i) (hD : i<D) :
    ring D 1 i = i-1 := by
  simp only [ring, show i≠D by omega,ite_false,Nat.mod_eq_of_lt (show 1<D by omega)]
  rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]
  omega

theorem w_modzero (g j : Nat) (hg : 3 ≤ g) (hj : j<g) :
    w g (3*j) = 3*j := by
  by_cases z : j=0
  · subst j; simpa using w_zero g hg
  unfold w
  rw [ring1_interior _ _ (by omega) (by omega)]
  rw [show 3*j-1=a g 2 (g-j+1) by simp [a]; split_ifs <;> omega]
  rw [fA g _ hg (by omega),Nat.mod_eq_of_lt (by omega)]
  simp [a]; split_ifs <;> omega

theorem w_modone (g j : Nat) (hg : 3 ≤ g) (hj : j<g) :
    w g (3*j+1) = if j+1=g then 3*g else 3*j+2 := by
  unfold w
  rw [ring1_interior _ _ (by omega) (by omega)]
  by_cases z : j=0
  · subst j
    rw [show 3*0+1-1=a g 2 0 by simp [a],fA g 0 hg (by omega)]
    rw [Nat.mod_eq_of_lt (by omega)]
    simp [a]; split_ifs <;> omega
  rw [show 3*j+1-1=a g 2 (2*g+1-j) by simp [a]; split_ifs <;> omega]
  rw [fA g _ hg (by omega),Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]
  have hx : 2*g+1-j+g-(2*g+1)=g-j := by omega
  rw [hx]
  simp [a]; split_ifs <;> omega

theorem w_modtwo (g j : Nat) (hg : 3 ≤ g) (hj : j<g) :
    w g (3*j+2) = 3*j+1 := by
  unfold w
  rw [ring1_interior _ _ (by omega) (by omega)]
  by_cases z : j=0
  · subst j
    rw [show 3*0+2-1=b g 2 0 by simp [b],fB g 0 hg (by omega)]
    simp [b]
  rw [show 3*j+2-1=b g 2 (g-j) by simp [b]; split_ifs <;> omega]
  rw [fB g _ hg (by omega)]
  simp [b]; split_ifs <;> omega

theorem w_sq (g i : Nat) (hg : 3 ≤ g) (hi : i≤3*g) :
    w g (w g i) =
      if i=3*g then 3*g-2 else if i=3*g-1 then 3*g
      else if i=3*g-2 then 3*g-1 else i := by
  by_cases hh : i=3*g
  · subst i
    rw [w_hub g hg,show 3*g-1=3*(g-1)+2 by omega,w_modtwo g _ hg (by omega)]
    simp; omega
  have hx : i=3*(i/3)+i%3 := by omega
  have hj : i/3<g := by omega
  have hm : i%3<3 := Nat.mod_lt _ (by decide)
  let j := i/3
  change i=3*j+i%3 at hx
  change j<g at hj
  interval_cases h : i%3
  · have eq : i=3*j := by omega
    rw [eq,w_modzero g j hg hj,w_modzero g j hg hj]
    split_ifs <;> omega
  · have eq : i=3*j+1 := by omega
    rw [eq,w_modone g j hg hj]
    by_cases z : j+1=g
    · rw [if_pos z,w_hub g hg]
      split_ifs <;> omega
    · rw [if_neg z,w_modtwo g j hg hj]
      split_ifs <;> omega
  · have eq : i=3*j+2 := by omega
    rw [eq,w_modtwo g j hg hj,w_modone g j hg hj]
    split_ifs <;> omega

#print axioms w_sq
end ModTwo450
