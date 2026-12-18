import Mathlib.Tactic
namespace Ledger465
set_option maxHeartbeats 4000000
section Algebra
variable {G : Type} [Group G]

theorem neg_pow_cut (f : G) (k : ℕ) (hk : 2 ≤ k) (h : f^k = 1) :
    f^(k-2) = (f^2)⁻¹ := by
  have he : f^(k-2)*f^2=1 := by rw [←pow_add,show k-2+2=k by omega,h]
  calc
    f^(k-2) = (f^(k-2)*f^2)*(f^2)⁻¹ := by group
    _ = _ := by rw [he,one_mul]

/-- The mixed crop reduces to constant algebra, independent of both periods. -/
theorem mixed_word (R H F S A B B0 U : G) (k r j : ℕ)
    (hk : 2 ≤ k) (hr : 2 ≤ r)
    (hF : F = R^3*H) (hS : S = R*F)
    (hA : A = F^(k-2)*S) (hB0power : B0 = F^j*S) (hB : B = F*B0)
    (hU : U = R*H*R*F) (hFk : F^k = 1) (hEr : (A*B)^r=1) :
    U*B*(A*B)^(r-2)*A*B0 =
       R*H*R^3*H*R⁻¹*H⁻¹*R*H := by
  have h1 := neg_pow_cut F k hk hFk
  have h2 := neg_pow_cut (A*B) r hr hEr
  have hB0 : B0=F⁻¹*B := by rw [hB]; group
  rw [h2,hB0,hU]
  calc
    R*H*R*F*B*((A*B)^2)⁻¹*A*(F⁻¹*B) = R*H*R*F*A⁻¹*(B⁻¹*F⁻¹*B) := by
      simp only [pow_two,mul_inv_rev]
      group
    _ = _ := by
      have hBB : B⁻¹*F⁻¹*B = S⁻¹*F⁻¹*S := by
        -- Both factors share the same final short move; its prefix is a long power.
        rw [hB,hB0power]
        group
      rw [hBB,hA,h1,hS,hF]
      simp only [pow_two,mul_inv_rev]
      group
end Algebra

def R (D i : ℕ) := if i=D then D else if i=0 then D-1 else i-1
def Rinv (D i : ℕ) := if i=D then D else if i=D-1 then 0 else i+1
def H (D i : ℕ) := if i=0 then D else if i=D then D-1 else if i=D-1 then 0 else i
def Hinv (D i : ℕ) := if i=D then 0 else if i=D-1 then D else if i=0 then D-1 else i

def mixed (D i : ℕ) :=
  R D (H D (R D (R D (R D (H D (Rinv D (Hinv D (R D (H D i)))))))))

inductive Defect where
  | X | Y
  deriving DecidableEq

def ordered : List Defect → Prop
  | .X :: .Y :: _ => False
  | _ :: tail => ordered tail
  | [] => True

theorem ordered_tail {a : Defect} {xs : List Defect} (h : ordered (a::xs)) : ordered xs := by
  cases a <;> cases xs with
  | nil => trivial
  | cons b ys => cases b <;> (first | exact h | exact False.elim h)

theorem monotone_blocks (xs : List Defect) (h : ordered xs) :
    ∃ y x, xs = List.replicate y .Y ++ List.replicate x .X := by
  induction xs with
  | nil => exact ⟨0,0,rfl⟩
  | cons a xs ih =>
    obtain ⟨y,x,hs⟩ := ih (ordered_tail h)
    cases a with
    | Y =>
      exact ⟨y+1,x,by simpa [List.replicate_succ] using congrArg (List.cons Defect.Y) hs⟩
    | X =>
      cases y with
      | zero =>
        exact ⟨0,x+1,by simpa [List.replicate_succ] using congrArg (List.cons Defect.X) hs⟩
      | succ y =>
        rw [hs] at h
        exact False.elim h

theorem ordered_run_bound (xs : List Defect) (rx ry : ℕ) (h : ordered xs)
    (hx : ¬ List.replicate rx .X <:+: xs) (hy : ¬ List.replicate ry .Y <:+: xs) :
    xs.length < rx+ry := by
  obtain ⟨y,x,hs⟩ := monotone_blocks xs h
  have hxx : x < rx := by
    by_contra! hn
    apply hx
    refine ⟨List.replicate y .Y, List.replicate (x-rx) .X, ?_⟩
    rw [List.append_assoc,← List.replicate_add,show rx+(x-rx)=x by omega,←hs]
  have hyy : y < ry := by
    by_contra! hn
    apply hy
    refine ⟨[], List.replicate (y-ry) .Y ++ List.replicate x .X, ?_⟩
    rw [List.nil_append,←List.append_assoc,←List.replicate_add,show ry+(y-ry)=y by omega,←hs]
  simp [hs]
  omega

theorem spacing_charge (R m k s d : ℕ)
    (hd : k ≤ (m+1)*d+m) (hs : s+d ≤ R*k) :
    (m+1)*s+k ≤ (m+1)*R*k+m := by
  have h := Nat.mul_le_mul_left (m+1) hs
  rw [Nat.mul_add] at h
  nlinarith

-- A high-loss defect can pay for three unpriced intervals.
-- The hypotheses are only a ledger: they need a separate geometric partition.
theorem absorb_unpriced (M R k len s u O d : ℤ)
    (hM : 0 ≤ M) (hR : 7 ≤ R) (hO : 0 ≤ O)
    (hu : u ≤ 3*O+2) (hs : len+s ≤ R*k+u)
    (hk : k ≤ (M+1)*(s+u)+M) (hd : k+O ≤ d) :
    (M+1)*len ≤ ((M+1)*R-1)*d + 5*(M+1)-1 := by
  have hm : 0 ≤ M+1 := by linarith
  have hA := mul_le_mul_of_nonneg_left hs hm
  have hB := mul_le_mul_of_nonneg_left hu (show 0 ≤ 2*(M+1) by linarith)
  have hN : 0 ≤ (M+1)*R-1-6*(M+1) := by
    nlinarith [mul_nonneg hm (show 0 ≤ R-7 by linarith)]
  have hC := mul_nonneg hN hO
  have hD := mul_le_mul_of_nonneg_left hd (show 0 ≤ (M+1)*R-1 by linarith)
  nlinarith

#print axioms absorb_unpriced
#print axioms monotone_blocks
#print axioms ordered_run_bound
#print axioms spacing_charge
#print axioms mixed_word
end Ledger465
