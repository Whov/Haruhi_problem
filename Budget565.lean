import Future565
namespace Budget565
open Future565 MaxRun479 Ledger465 Spacing468 Chain472 Spine473 PeriodTable464 Defect464 CropTable465
open Priced478 Aggregate480 Pack474 Controls509
set_option maxHeartbeats 5000000

theorem packPrice (g R m : Nat) (hg : 4≤g) (hR : 7≤R) (hm : 0<m)
    (raw xs : List Nat) (hc : Controls g (R+1) m raw) {N d : Nat}
    (hraw : (actual g xs ++ [0]) <:+: raw)
    (hpack : Partition467.Pack (P g) g xs N d) :
    (m:ℤ)*N≤((m:ℤ)*R-1)*d+(m:ℤ)*(R+8) := by
  obtain ⟨cs,_,hN,hd,hgood,hrender⟩ := completeSpine g (by omega) hpack
  have hf := hrender.trans hraw
  obtain ⟨hLead,hcap⟩ := Caps476.cell_caps g (R+1) hg raw (hc.pure 0 (by decide)) cs hgood hf
  have ht := Local477.cell_adjacent g (R+1) hg raw hc.noY hc.noX cs hgood hf
  obtain ⟨_,_,_,_,lossB⟩ := from_cells g R cs hgood hcap ht
  let rs := (split cs).2
  let ps := priced3 R none rs
  have hv : Valid3 R none rs := by
    refine local3 R none rs ?_ ?_ (by simp)
    · rintro ⟨z,j⟩ hi
      have h := hcap z j hi
      simpa [width] using Nat.succ_le_of_lt h
    · rintro ⟨⟨w,u⟩,i⟩ ⟨⟨v,z⟩,j⟩ a b hs hu hz
      change u=1 at hu
      change z=1 at hz
      subst u
      subst z
      exact Nat.le_of_lt_succ (ht a b w v i j hs)
  have no := noMax3 g R m _ hg (by omega) hm cs raw hgood hv hf hc.chain
  have hlegal : legal (m-1) (m-1) (flags3 R none rs) :=
    legal_maximal (m-1) _ (by simpa only [Nat.sub_add_cancel hm] using no)
  have key : ((m-1:ℕ):ℤ)+1=(m:ℤ) := by omega
  have hU := extra3 R rs
  have eqs := lengths3 R none rs
  rw [split_loss] at lossB
  have hdl : (cs.map Pack474.loss).sum≤d := hd
  have hend : cs.length≤(ps.map Prod.snd).sum+(2*R+1) := by
    have h := lengths_end cs R hLead hcap
    simpa only [ps,rs,eqs.2,(lengths R none (split cs).2).2] using h
  by_cases empty : rs=[]
  · have hc' : cs.length≤R := by
      have H := cover_len cs
      change (split cs).2=[] at empty
      rw [empty] at H
      simp at H
      omega
    have hM : (0:ℤ)≤m := by positivity
    have e : (N:ℤ)≤(R:ℤ)+8 := by exact_mod_cast (show N≤R+8 by omega)
    have t : 0≤(m:ℤ)*R-1 := by
      nlinarith only [show (1:ℤ)≤m by exact_mod_cast hm, show (7:ℤ)≤R by exact_mod_cast hR,
        mul_nonneg (show (0:ℤ)≤m-1 by omega) (show (0:ℤ)≤R by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_left e hM,mul_nonneg t (show (0:ℤ)≤d by positivity)]
  · have hr : 0<rs.length := List.length_pos_iff.mpr empty
    have W := Spacing468.aggregate (m-1) R cs.length (cs.map Pack474.loss).sum
      (heavy (rs.map heavyDef)) (2*R+1) ps hR hv hlegal hU (by
        change ps.length+heavy (rs.map heavyDef)+1≤_
        have h := eqs.1
        change ps.length=rs.length-1 at h
        change rs.length+heavy (rs.map heavyDef)≤_ at lossB
        omega) (by omega) (by omega)
    rw [key] at W
    have hT : 0≤(m:ℤ)*R-1 := by
      nlinarith only [show (7:ℤ)≤R by exact_mod_cast hR,
        mul_nonneg (show (0:ℤ)≤m-1 by omega) (show (0:ℤ)≤R by positivity)]
    have H := Spine473.restore_last (m:ℤ) ((m:ℤ)*R-1) cs.length d
      (cs.map Pack474.loss).sum ((m:ℤ)*(R+7)) N
      (by positivity) hT (by exact_mod_cast hdl) (by exact_mod_cast hN) W
    linarith

#print axioms packPrice
end Budget565
