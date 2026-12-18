import UniformCap553
import SmallWord552
namespace UniformReturn553
open SuperpermutationLowerBound SuperpermutationLowerBound.Refinement
open SuperpermutationLowerBound.Refinement.ChainReturns
open SuperpermutationLowerBound.ChainReturns
open PaidMotif SmallLedger552 Endpoints552
set_option maxHeartbeats 2000000
set_option maxRecDepth 30000

theorem excludes_at {n b R : ℕ} (hn : 18≤n) (hb : 4≤b) (hR : 4≤R)
    (hG : (cellG n (by omega))^(b+1)=1)
    (hPair : (cellNormalization n (by omega) (completedPair (b-1) b))^R=1)
    {hk : 7≤n+1} {p : OverlapPath (n+1)} {hp : IsBlockAligned p}
    (seg : BlockAlignedLightSegment hk p hp) :
    ¬ CellFactor (n-2) (repeatedCells (cells b (R-1)) 3) seg.deficitString := by
  obtain ⟨v,h⟩ := Nat.exists_eq_add_of_le (by omega : 7≤n)
  rw [Nat.add_comm] at h
  subst n
  simpa only [show v+7-2=v+5 by omega] using
    UniformCap553.triple_excludes v b R (by omega) hb hR hG hPair seg

theorem cap (m : ℕ) (hm : 6≤m) :
    SmallWord552.HasCap m (GeneralAlt.publicReturn m) 3 := by
  intro hk path hp seg
  have hR := (Public530.radius_bounds m hm).1
  have hpower := Public530.power m (by omega) (by omega)
  have hcell : (cellG (3*m) (by omega))^((2*m-1)+1)=1 := by
    rw [show (2*m-1)+1=2*m by omega]
    exact cellG_return_residue0 m _
  exact excludes_at (n:=3*m) (by omega) (by omega) hR hcell hpower seg

noncomputable def lower (m : ℕ) : ℕ :=
  let R := GeneralAlt.publicReturn m
  bound (3*m+1) (SmallWord552.priceP (2*m-1) R 3) (SmallWord552.priceT (2*m-1) R 3)

noncomputable def prior (m r : ℕ) : ℕ :=
  let b := 2*m-1
  let V := SmallLedger552.width (GeneralAlt.publicReturn m) r
  bound (3*m+1) (b+3/2+4/V) (2*(b:ℚ)-1-1/V)

def Claim : Prop := ∀ m : ℕ, 6≤m → Almanac.LowerBoundAt (3*m+1) (lower m)

theorem radius_ge_six (m : ℕ) (hm : 6≤m) : 6≤GeneralAlt.publicReturn m := by
  unfold GeneralAlt.publicReturn SuperpermutationBounds.ChainReturns.returnZero
  split_ifs with h
  · have H : 7∣3*m := Nat.dvd_of_mod_eq_zero h
    obtain ⟨k,hk⟩ := H
    omega
  · obtain ⟨hu,hun,_⟩ := SuperpermutationBounds.ChainReturns.inverseSeven_spec
        (by omega : 2≤3*m) h
    let u := SuperpermutationBounds.ChainReturns.inverseSeven (3*m)
    change 6≤u*(3*m-u)
    by_cases h₆ : 6≤u
    · simpa using Nat.mul_le_mul h₆ (show 1≤3*m-u by omega)
    · simpa using Nat.mul_le_mul hu (show 6≤3*m-u by omega)

theorem checked : Claim := by
  intro m hm w hw
  have hR := radius_ge_six m hm
  have he : endpointLoss 3 + 1≤width (GeneralAlt.publicReturn m) 3 := by
    have hC : (9:ℚ)≤((2*GeneralAlt.publicReturn m-3:ℕ):ℚ) := by
      exact_mod_cast (show 9≤2*GeneralAlt.publicReturn m-3 by omega)
    unfold endpointLoss width
    linarith
  exact SmallWord552.word m 3 hm (by decide) hR he (cap m hm) w hw

#print axioms cap
#print axioms checked
end UniformReturn553
