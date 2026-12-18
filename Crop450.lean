import ModTwo450

open Function Period448 Switch449 Geometry448 Assembly448 FixedHeld447 ModTwo450
namespace Crop450

theorem ring_small (D k i : Nat) (hk : k<D) (hi : i≤D) :
    ring D k i = if i=D then D else if i<k then i+D-k else i-k := by
  by_cases z : i=D
  · simp [ring,z]
  by_cases u : i<k
  · have hM : i+D-k<D := by omega
    simp [ring,z,u,Nat.mod_eq_of_lt hk,Nat.mod_eq_of_lt hM]
  · simp only [ring,z,u,ite_false,Nat.mod_eq_of_lt hk]
    rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]
    omega

theorem rot3_rot2 (D i : Nat) (hD : 6≤D) (hi : i≤D) :
    ring D 3 i = ring D 1 (ring D 2 i) := by
  rw [ring_small D 3 i (by omega) hi,
    ring_small D 1 (ring D 2 i) (by omega) (ring_bound _ _ _ (by omega)),
    ring_small D 2 i (by omega) hi]
  split_ifs <;> omega

theorem orbit_three (D i : Nat) (hD : 6≤D) :
    orbit D (D-3) i = if i=D then D else (i+3)%D := by
  have hm : (D-3)*(D-1) = 3+(D-4)*D := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show 4≤D by omega)
    rw [show 4+k-3=k+1 by omega,show 4+k-1=k+3 by omega,show 4+k-4=k by omega]
    ring
  simp [orbit,hm,←Nat.add_assoc,Nat.add_mul_mod_self_right]

theorem orbit_ring3 (D i : Nat) (hD : 6≤D) (hi : i≤D) :
    orbit D (D-3) (ring D 3 i) = i := by
  rw [orbit_three _ _ hD,ring_small D 3 i (by omega) hi]
  split_ifs <;>
    (first | omega | (rw [Nat.mod_eq_of_lt (by omega)]; omega) |
      (rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]; omega))

def zeros (D : Nat) {α : Type} (p : List α) := ((fun q => advance q 0)^[D-3]) p

theorem zero_get (D j : Nat) {α : Type} (p : List α) (hp : p.length=D+1)
    (hD : 6≤D) (hj : j≤D) :
    (zeros D p)[j]'(by rw [zeros,iterate0_len,hp]; omega) =
      p[ring D 3 j]'(by rw [hp]; exact Nat.lt_succ_of_le (ring_bound _ _ _ (by omega))) := by
  have e := iterate0_get D (D-3) p hp (by omega)
    (ring D 3 j) (ring_bound _ _ _ (by omega))
  simpa only [zeros,orbit_ring3 _ _ hD hj] using e

theorem w_sq_rot (g i : Nat) (hg : 3≤g) (hi : i≤3*g) :
    w g (w g (ring (3*g) 2 i)) = (i+(3*g-1))%(3*g+1) := by
  rw [w_sq g _ hg (ring_bound _ _ _ (by omega)),ring_small _ _ _ (by omega) hi]
  split_ifs <;>
    (try first | omega | (rw [Nat.mod_eq_of_lt (by omega)]; omega) |
      (rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]; omega))

theorem middle (g : Nat) {α : Type} (p : List α) (hp : p.length=3*g+1) (hg : 3≤g) :
    zeros (3*g) (((long (3*g))^[g-1]) (short (3*g) (((long (3*g))^[g]) p))) =
      p.rotate (3*g-1) := by
  let D := 3*g
  let x := (long D)^[g] p
  let y := short D x
  let z := (long D)^[g-1] y
  have hx : x.length=D+1 := (iterate_long_len D g p).trans hp
  have hy : y.length=D+1 := (short_len D x).trans hx
  have hz : z.length=D+1 := (iterate_long_len D (g-1) y).trans hy
  have hD : 6≤D := by dsimp [D]; omega
  change zeros D z = p.rotate (D-1)
  apply List.ext_getElem (by rw [zeros,iterate0_len,hz,List.length_rotate,hp])
  intro i h1 h2
  have hi : i≤D := by rw [List.length_rotate,hp] at h2; exact Nat.lt_succ_iff.mp h2
  rw [zero_get D i z hz hD hi]
  unfold z
  rw [iterate_long_get D (g-1) _ y hy hD (ring_bound _ _ _ (by omega))]
  rw [short_long_get D _ x hx hD (iterate_f_range D _ _ hD (ring_bound _ _ _ (by omega)))]
  rw [iterate_long_get D g _ p hp hD (ring_bound _ _ _ (by omega))]
  rw [List.getElem_rotate]
  have ht (k : Nat) : f D ((f D)^[g-1] k) = (f D)^[g] k := by
    rw [←Function.iterate_succ_apply' (f D) (g-1) k, show (g-1).succ=g by omega]
  congr 1
  rw [ht, rot3_rot2 D i hD hi,hp]
  exact w_sq_rot g i hg hi

theorem mixed_mid_return (g : Nat) {α : Type} (p : List α) (hp : p.length=3*g+1) (hg : 3≤g) :
    (zeros (3*g) (((long (3*g))^[g-1]) (short (3*g) (((long (3*g))^[g]) p)))).rotate 2 = p := by
  rw [middle g p hp hg,List.rotate_rotate,show 3*g-1+2=p.length by omega]
  simp

def longRaw (D : Nat) := List.replicate (D-2) 0 ++ [2]
def shortRaw (D : Nat) := List.replicate (D-3) 0 ++ [2]

def rawCrop (g : Nat) :=
  (List.replicate g (longRaw (3*g))).flatten ++ shortRaw (3*g) ++
    (List.replicate (g-1) (longRaw (3*g))).flatten ++ List.replicate (3*g-3) 0

theorem literal_mid_return (g : Nat) {α : Type} (p : List α)
    (hp : p.length=3*g+1) (hg : 3≤g) :
    (walk p (rawCrop g)).rotate 2 = p := by
  unfold rawCrop
  rw [walk_append,walk_append,walk_append]
  unfold longRaw shortRaw
  rw [raw_repeated,←short_raw,raw_repeated,raw_zeros]
  exact mixed_mid_return g p hp hg

#print axioms literal_mid_return
#print axioms mixed_mid_return
end Crop450
