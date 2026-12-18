import FixedHeld447
import Mathlib.Data.List.OfFn

open Function
namespace Period448

def f (D i : Nat) : Nat :=
  if i = 0 then D else if i = D-1 then D-3 else if i = D then D-4
  else (i+D-3)%D

def a (g r k : Nat) : Nat :=
  if k = 0 then 0 else if k = 1 then 3*g+r-2
  else if r = 0 then 3*(g-k)
  else if k < g+1 then 3*(g-k)+r
  else if k = g+1 then 3*g+2*r-5
  else if r = 1 then 3*(2*g-k)
  else 3*(2*g+1-k)

def b (g r k : Nat) : Nat :=
  if r = 0 then
    if k = 0 then 1 else if k < g then 3*(g-k)-1
    else if k = g then 3*g-3 else 3*(2*g-k)-2
  else if r = 1 then
    if k = 0 then 2 else if k = 1 then 3*g-2
    else 3*(g-k)+2
  else
    if k = 0 then 1 else 3*(g-k)+1

def A (g r : Nat) := if r = 0 then g else 2*g+r-1
def B (g r : Nat) := if r = 0 then 2*g-1 else g

theorem f_small (D i : Nat) (hD : 3 ≤ D) (hi : i ≤ D) :
    f D i = if i = 0 then D else if i = D-1 then D-3 else if i = D then D-4
      else if i < 3 then i+D-3 else i-3 := by
  unfold f
  split_ifs with h0 h1 h2 h3
  · rfl
  · rfl
  · rfl
  · exact Nat.mod_eq_of_lt (by omega)
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    omega

set_option maxHeartbeats 1000000 in
theorem a_step (g r k : Nat) (hg : 3 ≤ g) (hr : r < 3) (hk : k < A g r) :
    f (3*g+r-2) (a g r k) = a g r ((k+1) % A g r) := by
  have hmod : (k+1) % A g r = if k+1 < A g r then k+1 else 0 := by
    split <;> rename_i h
    · exact Nat.mod_eq_of_lt h
    · have : k+1 = A g r := by omega
      rw [this, Nat.mod_self]
  rw [hmod]
  clear hmod
  split <;> rw [f_small _ _ (by omega)]
  all_goals
    interval_cases r <;> simp [a,A] at * <;> split_ifs <;> (first | contradiction | omega)

set_option maxHeartbeats 1000000 in
theorem b_step (g r k : Nat) (hg : 3 ≤ g) (hr : r < 3) (hk : k < B g r) :
    f (3*g+r-2) (b g r k) = b g r ((k+1) % B g r) := by
  have hmod : (k+1) % B g r = if k+1 < B g r then k+1 else 0 := by
    split <;> rename_i h
    · exact Nat.mod_eq_of_lt h
    · have : k+1 = B g r := by omega
      rw [this, Nat.mod_self]
  rw [hmod]
  clear hmod
  split <;> rw [f_small _ _ (by omega)]
  all_goals
    interval_cases r <;> simp [b,B] at * <;> split_ifs <;> (first | contradiction | omega)

theorem cover (g r i : Nat) (hg : 3 ≤ g) (hr : r < 3) (hi : i ≤ 3*g+r-2) :
    (∃ k < A g r, a g r k = i) ∨ (∃ k < B g r, b g r k = i) := by
  by_cases z : i = 0
  · left; exact ⟨0, by unfold A; split <;> omega, by simp [a,z]⟩
  by_cases t : i = 3*g+r-2
  · left; exact ⟨1, by unfold A; split <;> omega, by simp [a,t]⟩
  interval_cases r
  · by_cases u : i = 3*g-3
    · right; refine ⟨g, by simp [B]; omega, ?_⟩
      simp [b]; split_ifs <;> omega
    have h : i%3 < 3 := Nat.mod_lt _ (by decide)
    interval_cases j : i%3
    · left; refine ⟨g-i/3, ?_, ?_⟩
      · simp [A]; omega
      · simp [a]; split_ifs <;> omega
    · right; by_cases w : i = 1
      · exact ⟨0, by simp [B]; omega, by simp [b,w]⟩
      refine ⟨2*g-(i+2)/3, ?_, ?_⟩
      · simp [B]; omega
      · simp [b]; split_ifs <;> omega
    · right; refine ⟨g-(i+1)/3, ?_, ?_⟩
      · simp [B]; omega
      · simp [b]; split_ifs <;> omega
  · by_cases u : i = 3*g-3
    · left; refine ⟨g+1, by simp [A]; omega, ?_⟩
      simp [a]; split_ifs <;> omega
    by_cases w' : i = 3*g-2
    · right; exact ⟨1, by simp [B]; omega, by simp [b,w']⟩
    have h : i%3 < 3 := Nat.mod_lt _ (by decide)
    interval_cases j : i%3
    · left; refine ⟨2*g-i/3, ?_, ?_⟩
      · simp [A]; omega
      · simp [a]; split_ifs <;> omega
    · left; refine ⟨g-(i-1)/3, ?_, ?_⟩
      · simp [A]; omega
      · simp [a]; split_ifs <;> omega
    · right; by_cases w : i = 2
      · exact ⟨0, by simp [B]; omega, by simp [b,w]⟩
      refine ⟨g-(i-2)/3, ?_, ?_⟩
      · simp [B]; omega
      · simp [b]; split_ifs <;> omega
  · by_cases u : i = 3*g-1
    · left; refine ⟨g+1, by simp [A]; omega, ?_⟩
      simp [a]; split_ifs <;> omega
    have h : i%3 < 3 := Nat.mod_lt _ (by decide)
    interval_cases j : i%3
    · left; refine ⟨2*g+1-i/3, ?_, ?_⟩
      · simp [A]; omega
      · simp [a]; split_ifs <;> omega
    · right; by_cases w : i = 1
      · exact ⟨0, by simp [B]; omega, by simp [b,w]⟩
      refine ⟨g-(i-1)/3, ?_, ?_⟩
      · simp [B]; omega
      · simp [b]; split_ifs <;> omega
    · left; refine ⟨g-(i-2)/3, ?_, ?_⟩
      · simp [A]; omega
      · simp [a]; split_ifs <;> omega

theorem phase {f e : Nat → Nat} {N : Nat} (hN : 0 < N)
    (h : ∀ k < N, f (e k) = e ((k+1)%N)) (m k : Nat) (hk : k < N) :
    (f^[m]) (e k) = e ((k+m)%N) := by
  induction m with
  | zero => simp [Nat.mod_eq_of_lt hk]
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih, h _ (Nat.mod_lt _ hN)]
    congr 1
    simpa [Nat.add_assoc] using (Nat.mod_add_mod (k+m) N 1)

def period (g r : Nat) := if r=1 then 2*g else A g r * B g r

theorem cycle_period (g r i : Nat) (hg : 3 ≤ g) (hr : r < 3) (hi : i ≤ 3*g+r-2) :
    ((f (3*g+r-2))^[period g r]) i = i := by
  have hdA : A g r ∣ period g r := by
    by_cases h : r=1
    · subst r; simp [period,A]
    · exact ⟨B g r, by simp [period,h]⟩
  have hdB : B g r ∣ period g r := by
    by_cases h : r=1
    · subst r; exact ⟨2, by simp [period,B]; omega⟩
    · exact ⟨A g r, by simp [period,h,Nat.mul_comm]⟩
  rcases cover g r i hg hr hi with ⟨k,hk,rfl⟩ | ⟨k,hk,rfl⟩
  · rw [phase (by omega) (fun k hk => a_step g r k hg hr hk) _ _ hk]
    rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd hdA, Nat.add_zero, Nat.mod_mod, Nat.mod_eq_of_lt hk]
  · rw [phase (by omega) (fun k hk => b_step g r k hg hr hk) _ _ hk]
    rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd hdB, Nat.add_zero, Nat.mod_mod, Nat.mod_eq_of_lt hk]

#print axioms cycle_period
end Period448
