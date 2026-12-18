import Mathlib.Tactic
namespace FourSwap512
def z (D j : Nat) := if j=D then D else if j=D-1 then 0 else j+1
def zi (D j : Nat) := if j=D then D else if j=0 then D-1 else j-1
def rp (D j : Nat) := if j<D-1 then j+2 else j-(D-1)
def rm (D j : Nat) := if j<2 then j+(D-1) else j-2
def q (D j : Nat) := z D (rm D (zi D (rp D j)))
theorem q_mid (D j : Nat) (hD : 4 ≤ D) (hl : 1 ≤ j) (hu : j ≤ D-3) :
    q D j=j := by
  have a : rp D j=j+2 := by simp [rp,show j<D-1 by omega]
  have b : zi D (j+2)=j+1 := by simp [zi,show j+2≠D by omega] <;> omega
  have c : rm D (j+1)=j-1 := by simp [rm,show ¬ j+1<2 by omega] <;> omega
  have d : z D (j-1)=j := by simp [z,show j-1≠D by omega,show j-1≠D-1 by omega] <;> omega
  rw [q,a,b,c,d]

theorem k0 (D : Nat) (hD : 4 ≤ D) : q D (0) = (D) := by
  have ha : rp D (0) = (2) := by unfold rp; split_ifs <;> omega
  have hb : zi D (2) = (1) := by simp [zi,show (2:Nat)≠D by omega]
  have hc : rm D (1) = (D) := by unfold rm; split_ifs <;> omega
  have hd : z D (D) = (D) := by unfold z; split_ifs <;> omega
  rw [q,ha,hb,hc,hd]

theorem k1 (D : Nat) (hD : 4 ≤ D) : q D (D-2) = (D-1) := by
  have ha : rp D (D-2) = (D) := by unfold rp; split_ifs <;> omega
  have hb : zi D (D) = (D) := by unfold zi; split_ifs <;> omega
  have hc : rm D (D) = (D-2) := by unfold rm; split_ifs <;> omega
  have hd : z D (D-2) = (D-1) := by unfold z; split_ifs <;> omega
  rw [q,ha,hb,hc,hd]

theorem k2 (D : Nat) (hD : 4 ≤ D) : q D (D-1) = (D-2) := by
  have ha : rp D (D-1) = (0) := by unfold rp; split_ifs <;> omega
  have hb : zi D (0) = (D-1) := by unfold zi; split_ifs <;> omega
  have hc : rm D (D-1) = (D-3) := by unfold rm; split_ifs <;> omega
  have hd : z D (D-3) = (D-2) := by unfold z; split_ifs <;> omega
  rw [q,ha,hb,hc,hd]

theorem k3 (D : Nat) (hD : 4 ≤ D) : q D (D) = (0) := by
  have ha : rp D (D) = (1) := by unfold rp; split_ifs <;> omega
  have hb : zi D (1) = (0) := by simp [zi,show (1:Nat)≠D by omega]
  have hc : rm D (0) = (D-1) := by unfold rm; split_ifs <;> omega
  have hd : z D (D-1) = (0) := by unfold z; split_ifs <;> omega
  rw [q,ha,hb,hc,hd]

theorem q_sq (D j : Nat) (hD : 4 ≤ D) (hj : j ≤ D) : q D (q D j) = j := by
  by_cases hm : 1 ≤ j ∧ j ≤ D-3
  · rw [q_mid D j hD hm.1 hm.2,q_mid D j hD hm.1 hm.2]
  · have h : j=0 ∨ j=D-2 ∨ j=D-1 ∨ j=D := by omega
    rcases h with h|h|h|h
    · rw [h,k0 D hD,k3 D hD]
    · rw [h,k1 D hD,k2 D hD]
    · rw [h,k2 D hD,k1 D hD]
    · rw [h,k3 D hD,k0 D hD]

#print axioms q_sq
end FourSwap512
