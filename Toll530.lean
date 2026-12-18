import Mathlib.Tactic
namespace Toll530
variable {G : Type*} [Group G]
theorem motif_normalization (A B M : G) {r : ℕ}
    (hM : M = A*(B*A)^r) (hR : (B*A)^(r+1) = 1) :
    M = B⁻¹ := by
  apply eq_inv_of_mul_eq_one_right
  rw [hM,← mul_assoc,← pow_succ',hR]

theorem cancellation (g rho M : G) {L t P : ℕ}
    (hp : g^P=1) (ht : t+1+L=P) (hm : M=(rho*g⁻¹)⁻¹) :
    g^t * (M * (rho * g^L)) = 1 := by
  have h : (rho*g⁻¹)⁻¹ * (rho*g^L) = g*g^L := by group
  rw [hm,h,← mul_assoc,← pow_succ,← pow_add,ht,hp]

/-- If every interior alternating piece is at least two shorter than the
usual odd cap, the two end pieces together contribute at most four extra. -/
theorem endpoint_mass (K : ℕ) (hK : 2≤K) (xs : List ℕ)
    (hcap : ∀ x ∈ xs, x≤K)
    (hmid : ∀ pre x post, xs=pre++x::post → pre≠[] → post≠[] → x≤K-2) :
    xs.sum ≤ (K-2)*xs.length + 4 := by
  cases xs with
  | nil => simp
  | cons a as =>
    have ha := hcap a (by simp)
    by_cases h0 : as=[]
    · subst as; simp; omega
    · let b := as.getLast h0
      let mid := as.dropLast
      have hsplit : as=mid++[b] := (List.dropLast_append_getLast h0).symm
      have hb := hcap b (by rw [hsplit]; simp)
      have hbound : ∀ x∈mid, x≤K-2 := by
        intro x hx
        obtain ⟨pre,post,h⟩ := List.mem_iff_append.mp hx
        apply hmid (a::pre) x (post++[b]) _ (by simp) (by simp)
        rw [hsplit,show mid=pre++x::post from h]
        simp [List.append_assoc]
      have bound (zs : List ℕ) (hh : ∀ x∈zs, x≤K-2) :
          zs.sum ≤ (K-2)*zs.length := by
        induction zs with
        | nil => simp
        | cons z zs ih =>
          have hz := hh z (by simp)
          have ht := ih (fun x hx => hh x (by simp [hx]))
          simp only [List.sum_cons,List.length_cons,Nat.mul_succ]
          omega
      have hsum := bound mid hbound
      rw [hsplit]
      simp only [List.sum_cons,List.sum_append,List.sum_nil,Nat.add_zero,List.length_cons,
        List.length_append,List.length_nil]
      rw [Nat.mul_add,Nat.mul_add]
      omega

/-- The archive's weighted-defect ledger also accepts the new endpoint
constant, provided the coefficient C is at least five. -/
theorem defect_mass (C J U Z B W D N M : ℚ) (hc : 5≤C)
    (hb : 0≤B) (hw : 0≤W)
    (hu : U≤B+W) (hz : Z≤2*W) (hj : J≤D)
    (hd : 2*B+8*W+D+1≤N)
    (hm : M≤C*J+(C+4)*(U+Z+1)+U) :
    M≤C*N+4 := by
  have h1 := mul_le_mul_of_nonneg_left hj (by linarith : 0≤C)
  have h2 := mul_le_mul_of_nonneg_left (show U+Z+1≤B+3*W+1 by linarith)
    (by linarith : 0≤C+4)
  have h3 := mul_le_mul_of_nonneg_left hd (by linarith : 0≤C)
  have h4 := mul_nonneg (show 0≤C-5 by linarith) hb
  have h5 := mul_nonneg (show 0≤5*C-13 by linarith) hw
  nlinarith
#print axioms motif_normalization
#print axioms cancellation
#print axioms endpoint_mass
#print axioms defect_mass
end Toll530
