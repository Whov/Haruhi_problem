import Orders513
open Function
namespace YOrders513
open Orders513 DefectChart512 CycleSteps512

def seq (g k : Nat) :=
  if k=0 then 0 else if k<2*g then big g k else if k=2*g then 1 else small g (k-2*g)

theorem big_last (g : Nat) (hg : 4≤g) : big g (2*g) = 2 := by
  rw [bigEven _ _ (by omega) (by omega)]
  omega

theorem big_prev (g : Nat) (hg : 4≤g) : big g (2*g-1) = 3 := by
  rw [bigOdd _ _ (by omega) (by omega)]
  omega

theorem big_ge4 (g k : Nat) (hg : 4≤g) (hl : 1≤k) (hh : k<2*g-1) : 4≤big g k := by
  by_cases h : 3≤k
  · by_cases hm : k%2=1
    · rw [bigOdd _ _ h hm]; omega
    · rw [bigEven _ _ h (by omega)]; omega
  · have hh : k=1 ∨ k=2 := by omega
    rcases hh with h|h <;> simp [big,h] <;> omega

theorem seq_mid (g k : Nat) (hl : 1≤k) (hh : k<2*g) : seq g k=big g k := by
  simp [seq,show k≠0 by omega,hh]

theorem seq_tail (g k : Nat) (hh : 2*g<k) : seq g k=small g (k-2*g) := by
  simp [seq,show k≠0 by omega,show ¬ k<2*g by omega,show k≠2*g by omega]

theorem step (g k : Nat) (hg : 4≤g) (hk : k<3*g) :
    Y (3*g) (seq g k)=seq g ((k+1)%(3*g)) := by
  have hh := Y_glue_split g hg
  by_cases hl : k+1=3*g
  · rw [hl,Nat.mod_self,seq_tail g k (by omega),show k-2*g=g-1 by omega,
      small_pos _ _ (by omega),show 3*g+1-3*(g-1)=4 by omega,Y_other _ _ (by omega)]
    simp [X,seq]
  rw [Nat.mod_eq_of_lt (by omega)]
  by_cases h : k=0 ∨ k=2*g-1 ∨ k=2*g
  · rcases h with h|h|h
    · rw [h,show seq g 0=0 by simp [seq],seq_mid g 1 (by omega) (by omega),hh.1]
      simp [big]
    · rw [h,seq_mid _ _ (by omega) (by omega),big_prev g hg,hh.2.2.2,
        show 2*g-1+1=2*g by omega]
      simp [seq,show 2*g≠0 by omega]
    · rw [h,seq_tail g (2*g+1) (by omega),show 2*g+1-2*g=1 by omega,small_pos _ _ (by omega)]
      have hs : seq g (2*g)=1 := by simp [seq,show 2*g≠0 by omega]
      rw [hs,hh.2.1]
      omega
  by_cases hm : k<2*g
  · rw [seq_mid g k (by omega) hm,seq_mid g (k+1) (by omega) (by omega),
      Y_other _ _ (big_ge4 g k hg (by omega) (by omega)),big_step g k hg (by omega),
      Nat.mod_eq_of_lt (by omega)]
  · rw [seq_tail g k (by omega),seq_tail g (k+1) (by omega)]
    have hsmall : 4≤small g (k-2*g) := by rw [small_pos _ _ (by omega)]; omega
    rw [Y_other _ _ hsmall,small_step g (k-2*g) hg (by omega),Nat.mod_eq_of_lt (by omega)]
    congr 1
    omega

theorem cover (g j : Nat) (hg : 4≤g) (hj : j≤3*g) :
    j=2 ∨ ∃ k<3*g, seq g k=j := by
  rcases x_cover g j hg hj with ⟨k,hk,he⟩|⟨k,hk,he⟩
  · by_cases h : k=0
    · exact Or.inr ⟨0,by omega,by simpa [h,seq,small] using he⟩
    · refine Or.inr ⟨2*g+k,by omega,?_⟩
      rw [seq_tail _ _ (by omega),show 2*g+k-2*g=k by omega,he]
  · by_cases h : k=2*g
    · exact Or.inl (by rw [h,big_last g hg] at he; exact he.symm)
    by_cases h0 : k=0
    · refine Or.inr ⟨2*g,by omega,?_⟩
      simpa [seq,show 2*g≠0 by omega,h0,big] using he
    · exact Or.inr ⟨k,by omega,by rw [seq_mid _ _ (by omega) (by omega),he]⟩

theorem Y_order (g j : Nat) (hg : 4≤g) (hj : j≤3*g) : (Y (3*g))^[3*g] j=j := by
  rcases cover g j hg hj with h|⟨k,hk,he⟩
  · rw [h]
    have hs : Y (3*g) 2=2 := (Y_glue_split g hg).2.2.1
    -- Keep the step function fixed while inducting on the iteration count.
    have hfix (m : Nat) : (Y (3*g))^[m] 2=2 := by
      induction m with
      | zero => rfl
      | succ m ih => rw [Function.iterate_succ_apply',ih,hs]
    exact hfix (3*g)
  · rw [←he,Period448.phase (by omega) (step g · hg) _ _ hk,
      Nat.add_mod_right,Nat.mod_eq_of_lt hk]

#print axioms Y_order
end YOrders513
