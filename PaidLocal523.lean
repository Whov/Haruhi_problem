import Mathlib.Tactic
namespace PaidLocal523
def g (n i : ℕ) : ℕ :=
 if i=0 then 0 else if i=1 then 5 else if i=2 then 4
 else if i+3≤n then i+3 else if i+2=n then 2 else if i+1=n then 3 else 1
def gi (n i : ℕ) : ℕ :=
 if i=0 then 0 else if i=1 then n else if i=2 then n-2 else if i=3 then n-1
 else if i=4 then 2 else if i=5 then 1 else i-3
def rho (n i : ℕ) : ℕ := if i≤1 then i else if i<n then i+1 else 2
def b (n i : ℕ) : ℕ :=
 if i=0 then 0 else if i=1 then 2 else if i=2 then n-1 else if i=3 then n
 else if i=4 then 3 else if i=5 then 1 else i-2
def d (n i : ℕ) : ℕ :=
 if i=1 then 3 else if i=3 then 1 else if i=n-1 then n else if i=n then n-1 else i
def y (n i : ℕ) : ℕ := if i<n-2 then i+3 else if i=n-2 then 2 else if i=n-1 then 1 else 0
def rot (n i : ℕ) : ℕ := if i=n then n else if i+6<n then i+6 else i+6-n
theorem b_eq (n i : ℕ) (hn : 12≤n) (hi : i≤n) : rho n (gi n i) = b n i := by
  grind (splits := 75) [rho, gi, b]
theorem two_seams (n i : ℕ) (hn : 12≤n) (hi : i≤n) :
  b n (b n (rho n (g n i))) = d n i := by
  grind (splits := 100) [b, rho, g, d]
theorem short_row_shift (n i : ℕ) (hn : 12≤n) (hi : i≤n) :
  g n (d n (g n (y n i))) = y n (rot n i) := by
  grind (splits := 100) [g, d, y, rot]
def iter (f : ℕ → ℕ) : ℕ → ℕ → ℕ
 | 0, i => i
 | k+1, i => iter f k (f i)

def a0 (m j : ℕ) : ℕ :=
 if j=0 then 1 else if j<m then 3*j+2 else if j<2*m then 3*(j-m+1) else 1
def b0 (m j : ℕ) : ℕ := if j=0 then 2 else if j<m then 3*j+1 else 2
def h (n i : ℕ) : ℕ :=
 if i=1 then 3 else if i=3 then 1 else if i=n-1 then n else if i=n then n-1
 else if i≥5 ∧ i%3=2 then i+1
 else if i≥6 ∧ i%3=0 then i-1 else i
theorem iter_walk (f u : ℕ → ℕ) (j k : ℕ)
    (hs : ∀ t < j+k, f (u t) = u (t+1)) :
    iter f k (u j) = u (j+k) := by
  induction k generalizing j with
  | zero => simp [iter]
  | succ k ih =>
    rw [iter, hs j (by omega)]
    have e : j + (k+1) = (j+1)+k := by omega
    rw [e]
    exact ih (j+1) (fun t ht => hs t (by omega))
theorem a0_step (m j : ℕ) (hm : 4≤m) (hj : j<2*m) :
    g (3*m) (a0 m j) = a0 m (j+1) := by
  grind (splits := 100) [g, a0]
theorem b0_step (m j : ℕ) (hm : 4≤m) (hj : j<m) :
    g (3*m) (b0 m j) = b0 m (j+1) := by
  grind (splits := 100) [g, b0]
theorem a0_j (m j : ℕ) (hm : 4≤m) (hj : j<m) :
    h (3*m) (a0 m j) = a0 m (j+m) := by
  grind (splits := 100) [h,a0]
theorem a0_comm (m j : ℕ) (hm : 4≤m) (hj : j<m) :
    h (3*m) (a0 m (j+m)) = a0 m j := by
  grind (splits := 100) [h,a0]
theorem b0_j (m j : ℕ) (hm : 4≤m) (hj : j<m) :
    h (3*m) (b0 m j) = b0 m j := by
  grind (splits := 100) [h,b0]
theorem iter_add (f : ℕ→ℕ) (a b i : ℕ) :
    iter f (a+b) i = iter f b (iter f a i) := by
  induction a generalizing i with
  | zero => simp [iter]
  | succ a ih =>
    rw [show a+1+b=(a+b)+1 by omega, iter, iter, ih]
theorem half_turn (m i : ℕ) (hm : 4≤m) (hi : i≤3*m) :
    iter (g (3*m)) m i = h (3*m) i := by
  have aa (j : ℕ) (hj : j < m) :=
    iter_walk (g (3*m)) (a0 m) j m (fun t ht => a0_step m t hm (by omega))
  have bb (j : ℕ) (hj : j ≤ m) :=
    iter_walk (g (3*m)) (b0 m) 0 j (fun t ht => b0_step m t hm (by omega))
  by_cases h0 : i=0
  · subst i
    have a (k : ℕ) : iter (g (3*m)) k 0 = 0 := by
      induction k with
      | zero => rfl
      | succ k ih => simpa [iter,g] using ih
    simpa [h,show m ≠ 0 by omega, show 0 ≠ 3*m-1 by omega] using a m
  by_cases ha : ∃ j<m, a0 m j = i
  · obtain ⟨j,hj,rfl⟩ := ha
    rw [aa j hj, a0_j m j hm hj]
  by_cases hb : ∃ j<m, a0 m (j+m) = i
  · obtain ⟨j,hj,rfl⟩ := hb
    have hh := iter_walk (g (3*m)) (a0 m) (j+m) (m-j)
      (fun t ht => a0_step m t hm (by omega))
    rw [show j+m+(m-j)=2*m by omega] at hh
    have close : a0 m (2*m) = a0 m 0 := by simp [a0,show ¬2*m<m by omega,show 2*m≠0 by omega]
    rw [close] at hh
    conv_lhs => arg 2; rw [show m=(m-j)+j by omega]
    rw [iter_add, hh]
    simpa only [a0_comm m j hm hj, show m-j+j=m by omega, Nat.zero_add] using
      iter_walk (g (3*m)) (a0 m) 0 j (fun t ht => a0_step m t hm (by omega))
  have hc : ∃ j<m, b0 m j = i := by
    by_cases h1 : i=1
    · exact False.elim (ha ⟨0,by omega,by simp [a0,h1]⟩)
    by_cases h2 : i=2
    · exact ⟨0,by omega,by simp [b0,h2]⟩
    have hm3 : i%3<3 := Nat.mod_lt i (by decide)
    have hd := Nat.mod_add_div i 3
    by_cases hv : i%3=0
    · exact False.elim (hb ⟨i/3-1,by omega,by simp [a0,show m≠0 by omega,
        show ¬i/3-1+m<m by omega, show i/3-1+m<2*m by omega] <;> omega⟩)
    by_cases hv2 : i%3=2
    · exact False.elim (ha ⟨i/3,by omega,by simp [a0,show i/3≠0 by omega,
        show i/3<m by omega] <;> omega⟩)
    exact ⟨i/3,by omega,by simp [b0, show i/3≠0 by omega, show i/3<m by omega] <;> omega⟩
  obtain ⟨j,hj,rfl⟩ := hc
  have hclose : b0 m m=b0 m 0 := by simp [b0,show m≠0 by omega]
  have hj' := bb j (by omega)
  have hm' := bb m (by omega)
  simp only [Nat.zero_add] at hj' hm'
  have e : iter (g (3*m)) m (iter (g (3*m)) j (b0 m 0)) =
      iter (g (3*m)) j (iter (g (3*m)) m (b0 m 0)) := by
    rw [← iter_add, ← iter_add, Nat.add_comm j m]
  rw [hj',hm',hclose,hj'] at e
  exact e.trans (b0_j m j hm hj).symm
theorem half_invol (m i : ℕ) (hm : 4≤m) (hi : i≤3*m) :
    h (3*m) (h (3*m) i) = i := by
  grind (splits := 110) [h]
theorem half_commutes_with_seam (m i : ℕ) (hm : 4≤m) (hi : i≤3*m) :
    h (3*m) (d (3*m) i) = d (3*m) (h (3*m) i) := by
  grind (splits := 110) [h,d]


theorem g_le (n i : ℕ) (hn : 12≤n) (hi : i≤n) : g n i ≤ n := by
  grind (splits := 50) [g]
theorem h_le (m i : ℕ) (hm : 4≤m) (hi : i≤3*m) : h (3*m) i ≤ 3*m := by
  grind (splits := 50) [h]
theorem y_le (n i : ℕ) (hn : 12≤n) (hi : i≤n) : y n i ≤ n := by
  grind (splits := 50) [y]
theorem half_commutes_with_g (m i : ℕ) (hm : 4≤m) (hi : i≤3*m) :
    h (3*m) (g (3*m) i) = g (3*m) (h (3*m) i) := by
  rw [← half_turn m _ hm (g_le _ _ (by omega) hi), ← half_turn m i hm hi]
  have e (k j : ℕ) : iter (g (3*m)) k (g (3*m) j) =
      g (3*m) (iter (g (3*m)) k j) := by
    induction k generalizing j with
    | zero => rfl
    | succ k ih => simp only [iter]; exact ih (g (3*m) j)
  exact e m i
/-- A rotation by six relates two interior short-row coordinate charts. -/
theorem symbolic_chart (m i : ℕ) (hm : 4≤m) (hi : i≤3*m) :
    let n := 3*m
    g n (h n (b n (b n (rho n (g n (g n (h n (y n i)))))))) =
      y n (rot n i) := by
  dsimp
  let a := y (3*m) i
  have ha : a ≤ 3*m := y_le _ _ (by omega) hi
  have hh : h (3*m) a ≤ 3*m := h_le _ _ hm ha
  have hg : g (3*m) (h (3*m) a) ≤ 3*m := g_le _ _ (by omega) hh
  change g (3*m) (h (3*m) (b (3*m) (b (3*m) (rho (3*m)
    (g (3*m) (g (3*m) (h (3*m) a))))))) = _
  rw [two_seams _ _ (by omega) hg, half_commutes_with_seam _ _ hm hg,
     half_commutes_with_g _ _ hm hh, half_invol _ _ hm ha]
  exact short_row_shift _ _ (by omega) hi

def fixAll (n : ℕ) (f : ℕ → ℕ) : Prop := ∀ i : Fin (n+1), f i.val = i.val
instance (n : ℕ) (f : ℕ → ℕ) : Decidable (fixAll n f) := by unfold fixAll; infer_instance
set_option maxRecDepth 80000
set_option maxHeartbeats 4000000
-- A = rho G^(-2) = b G^(-1).
def pair' (n i : ℕ) : ℕ := b n (b n (gi n i))
theorem pair28 : fixAll 27 (iter (pair' 27) 92) := by decide +kernel
theorem pair31 : fixAll 30 (iter (pair' 30) 221) := by decide +kernel
theorem pair34 : fixAll 33 (iter (pair' 33) 266) := by decide +kernel
theorem orderData28 : fixAll 27 (iter (b 27) 27) ∧
    iter (b 27) 9 1 ≠ 1 := by decide +kernel
theorem orderData31 : fixAll 30 (iter (b 30) 15) ∧
    iter (b 30) 5 1 ≠ 1 ∧ iter (b 30) 3 1 ≠ 1 := by decide +kernel
theorem orderData34 : fixAll 33 (iter (b 33) 33) ∧
    iter (b 33) 11 1 ≠ 1 ∧ iter (b 33) 3 1 ≠ 1 := by decide +kernel
#print axioms orderData28
#print axioms orderData31
#print axioms orderData34
#print axioms symbolic_chart
#print axioms half_turn
#print axioms half_commutes_with_seam
#print axioms two_seams
#print axioms short_row_shift
#print axioms pair28
#print axioms pair31
#print axioms pair34
end PaidLocal523
