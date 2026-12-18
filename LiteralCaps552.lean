import SmallWord552
import Cap19_552
import Cap22_552
import Cap25_552

namespace LiteralCaps552
open SmallWord552 SmallLedger552 Endpoints552 SuperpermutationLowerBound.ChainReturns
set_option maxRecDepth 30000
set_option maxHeartbeats 2000000

theorem word19 (w : Almanac.Word 19) (hw : Almanac.IsSuperpermutation 19 w) :
    128405663871975648 ≤ w.length := by
  have he : GeneralAlt.publicReturn 6 = 65 := by decide +kernel
  have hcap : HasCap 6 (GeneralAlt.publicReturn 6) 2 := by
    rw [he]
    intro hk path hp seg
    exact GeneralAlt.CollisionFormula.excludes_at (n:=18) (by decide) Cap19_552.hit seg
  have hwidth : endpointLoss 2+1 ≤ width (GeneralAlt.publicReturn 6) 2 := by
    rw [he]
    norm_num [endpointLoss,width]
  have H := word 6 2 (by decide) (by decide) (by rw [he] <;> decide) hwidth hcap w hw
  have Hb : bound 19 (priceP 11 (GeneralAlt.publicReturn 6) 2)
      (priceT 11 (GeneralAlt.publicReturn 6) 2) = 128405663871975648 := by
    rw [he]
    unfold bound lam intercept priceP priceT width endpointLoss
    dsimp only
    rw [←Int.ceil_toNat,Rat.ceil_def']
    decide +kernel
  rwa [Hb] at H

#print axioms word19

theorem word22 (w : Almanac.Word 22) (hw : Almanac.IsSuperpermutation 22 w) :
    1177536880729508904316 ≤ w.length := by
  have he : GeneralAlt.publicReturn 7 = 6 := by decide +kernel
  have hcap : HasCap 7 (GeneralAlt.publicReturn 7) 3 := by
    rw [he]
    intro hk path hp seg
    exact GeneralAlt.CollisionFormula.excludes_at (n:=21) (by decide) Cap22_552.hit seg
  have hwidth : endpointLoss 3+1 ≤ width (GeneralAlt.publicReturn 7) 3 := by
    rw [he]
    norm_num [endpointLoss,width]
  have H := word 7 3 (by decide) (by decide) (by rw [he] <;> decide) hwidth hcap w hw
  have Hb : bound 22 (priceP 13 (GeneralAlt.publicReturn 7) 3)
      (priceT 13 (GeneralAlt.publicReturn 7) 3) = 1177536880729508904316 := by
    rw [he]
    unfold bound lam intercept priceP priceT width endpointLoss
    dsimp only
    rw [←Int.ceil_toNat,Rat.ceil_def']
    decide +kernel
  rwa [Hb] at H

#print axioms word22

theorem word25 (w : Almanac.Word 25) (hw : Almanac.IsSuperpermutation 25 w) :
    16157609068778478735921340 ≤ w.length := by
  have he : GeneralAlt.publicReturn 8 = 119 := by decide +kernel
  have hcap : HasCap 8 (GeneralAlt.publicReturn 8) 3 := by
    rw [he]
    intro hk path hp seg
    exact GeneralAlt.CollisionFormula.excludes_at (n:=24) (by decide) Cap25_552.hit seg
  have hwidth : endpointLoss 3+1 ≤ width (GeneralAlt.publicReturn 8) 3 := by
    rw [he]
    norm_num [endpointLoss,width]
  have H := word 8 3 (by decide) (by decide) (by rw [he] <;> decide) hwidth hcap w hw
  have Hb : bound 25 (priceP 15 (GeneralAlt.publicReturn 8) 3)
      (priceT 15 (GeneralAlt.publicReturn 8) 3) = 16157609068778478735921340 := by
    rw [he]
    unfold bound lam intercept priceP priceT width endpointLoss
    dsimp only
    rw [←Int.ceil_toNat,Rat.ceil_def']
    decide +kernel
  rwa [Hb] at H

#print axioms word25
end LiteralCaps552
