import Mathlib.Tactic
namespace Partition467

def Good (P g : Nat) : List Nat → Prop
  | [] => True
  | [x] => x+2 ≤ P
  | x::y::zs => x+2 ≤ P ∧ (g ≤ x → y+2 ≤ g) ∧ Good P g (y::zs)

def pairLoss (P g x y : Nat) := (P-2-x)+(g-2-y)
def singleLoss (P g x : Nat) := (P+g-2-2*(x+1))/2

inductive Pack (P g : Nat) : List Nat → Nat → Nat → Prop
  | nil : Pack P g [] 0 0
  | last (x : Nat) : g ≤ x → x+2 ≤ P → Pack P g [x] 0 0
  | single (x : Nat) {xs N d} : x < g → Pack P g xs N d →
      Pack P g (x::xs) (N+1) (d+singleLoss P g x)
  | double (x y : Nat) {xs N d} : g ≤ x → x+2 ≤ P → y+2 ≤ g →
      Pack P g xs N d → Pack P g (x::y::xs) (N+1) (d+pairLoss P g x y)

theorem exists_pack (P g : Nat) (xs : List Nat) (h : Good P g xs) :
    ∃ N d, Pack P g xs N d := by
  cases xs with
  | nil => exact ⟨0,0,.nil⟩
  | cons x ys =>
    cases ys with
    | nil =>
      by_cases hx : g ≤ x
      · exact ⟨0,0,.last x hx h⟩
      · have ht : x < g := by omega
        exact ⟨_,_,Pack.single x ht (Pack.nil (P := P) (g := g))⟩
    | cons y zs =>
      rcases h with ⟨hxp,hnext,hy⟩
      by_cases hx : g ≤ x
      · have hz : Good P g zs := by
          cases zs with
          | nil => trivial
          | cons z zs => exact hy.2.2
        obtain ⟨N,d,hp⟩ := exists_pack P g zs hz
        exact ⟨N+1,d+pairLoss P g x y,.double x y hx hxp (hnext hx) hp⟩
      · obtain ⟨N,d,hp⟩ := exists_pack P g (y::zs) hy
        exact ⟨N+1,d+singleLoss P g x,.single x (by omega) hp⟩
termination_by xs.length

theorem pair_zero (P g x y : Nat) (hx : x+2 ≤ P) (hy : y+2 ≤ g) :
    pairLoss P g x y = 0 ↔ (x+2=P ∧ y+2=g) := by
  unfold pairLoss; omega

theorem pair_one (P g x y : Nat) (hx : x+2 ≤ P) (hy : y+2 ≤ g) :
    pairLoss P g x y = 1 ↔
    (x+3=P ∧ y+2=g) ∨ (x+2=P ∧ y+3=g) := by
  unfold pairLoss; omega

theorem singleton_heavy (P g x : Nat) (h : g+6 ≤ P) (hx : x < g) :
    2 ≤ singleLoss P g x := by
  unfold singleLoss; omega

theorem counts (P g : Nat) (h : g+2 ≤ P) {xs N d} (p : Pack P g xs N d) :
    xs.length ≤ 2*N+1 ∧
    2*(xs.sum+xs.length)+2*d ≤ (P+g-2)*xs.length+(P-g) := by
  induction p with
  | nil => simp
  | last x hx hm =>
    simp
    omega
  | @single x xs N d hx hp ih =>
    rcases ih with ⟨hn,hw⟩
    simp only [List.length_cons,List.sum_cons,Nat.mul_succ]
    unfold singleLoss
    omega
  | @double x y xs N d hx hm hy hp ih =>
    rcases ih with ⟨hn,hw⟩
    simp only [List.length_cons,List.sum_cons,Nat.mul_succ]
    unfold pairLoss
    omega

-- First gap cropping consumes one real long move, not a change of
-- the labels on surviving groups.
theorem crop_first (P g x L K N d : Nat) (xs : List Nat)
    (hP : g+2 ≤ P) (_hx : x+1=P) (hK : K+1 = (x::xs).length)
    (hL : L = (x::xs).sum) (p : Pack P g ((x-1)::xs) N d) :
    K+1 ≤ 2*N+1 ∧
    2*(L+K+1)+2*d ≤ (P+g-2)*(K+1)+(P-g+2) := by
  obtain ⟨hn,hw⟩ := counts P g hP p
  simp only [List.length_cons,List.sum_cons] at hn hw hK hL
  rw [hK]; rw [hL]
  omega

theorem capped_good (P g x : Nat) (hP : 2 ≤ P) (xs : List Nat)
    (ht : Good P g xs)
    (hd : ∀ y ys, xs = y::ys → g ≤ x → y+2 ≤ g) :
    Good P g (min x (P-2)::xs) := by
  have hm : min x (P-2)+2 ≤ P := by have := min_le_right x (P-2); omega
  cases xs with
  | nil => exact hm
  | cons y ys =>
    refine ⟨hm,?_,ht⟩
    intro hy
    exact hd y ys rfl (le_trans hy (min_le_left x (P-2)))

theorem capped_actual_pack (P g x : Nat) (xs : List Nat)
    (hP : g+2 ≤ P) (hx : x+1 ≤ P) (ht : Good P g xs)
    (hd : ∀ y ys, xs = y::ys → g ≤ x → y+2 ≤ g) :
    ∃ N d, Pack P g (min x (P-2)::xs) N d ∧
      (x::xs).length ≤ 2*N+1 ∧
      2*((x::xs).sum+(x::xs).length)+2*d ≤ (P+g-2)*(x::xs).length+(P-g+2) := by
  have h := capped_good P g x (by omega) xs ht hd
  obtain ⟨N,d,hp⟩ := exists_pack P g _ h
  obtain ⟨hn,hw⟩ := counts P g hP hp
  refine ⟨N,d,hp,?_,?_⟩
  · simpa using hn
  · simp only [List.length_cons,List.sum_cons] at hw ⊢
    have hc : x ≤ min x (P-2)+1 := by omega
    omega

#print axioms capped_actual_pack
#print axioms exists_pack
#print axioms pair_zero
#print axioms pair_one
#print axioms singleton_heavy
#print axioms counts
#print axioms crop_first
end Partition467
