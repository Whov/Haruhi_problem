import LowerBounds.TropicS13.DataAlpha
import LowerBounds.TropicS13.DataCegar
import LowerBounds.TropicS13.DataStates
import LowerBounds.TropicS13.DataOv

namespace SuperpermLowerBounds.Tropic.TropicS13
open SuperpermLowerBounds.Tropic
local notation "sel(" c ", " a ", " b ")" => @Bool.rec (fun _ => _) b a c

private noncomputable def decOpt (v : Nat) : Option Nat :=
  sel(Nat.beq v 0, none, some (Nat.sub v 1))

noncomputable def cert : TropicCert where
  k := 13
  D_track := 3
  cn := 94
  bn := 4086
  q := 571
  A := 5616
  bias := 22274
  ALPHA := 144
  V := 39353
  numCegar := 972
  symInfo := fun a =>
    let v := get_symInfo a
    (Nat.mod v 16, Nat.mod (Nat.div v 16) 16, Nat.div v 256)
  symId := fun m d t => decOpt (get_symId ((m * 4 + d) * 5 + t))
  d1State := get_d1State
  stD0 := fun u => Nat.beq (get_stD0 u) 1
  stPsi := fun u f =>
    sel(Nat.beq f 0, decOpt (get_stPsi0 u), sel(Nat.beq f 1, decOpt (get_stPsi1 u), decOpt (get_stPsi2 u)))
  stPar := get_stPar
  stSym := get_stSym
  stFail := get_stFail
  stFailSteps := get_stFailSteps
  maxPsi := fun s f =>
    sel(Nat.beq f 0, decOpt (get_maxPsi0 s), sel(Nat.beq f 1, decOpt (get_maxPsi1 s), decOpt (get_maxPsi2 s)))
  cegarForb := get_cegarForb
  cegarWit := fun fid =>
    let v := get_cegarWit fid
    (Nat.mod v 1048576, Nat.mod (Nat.div v 1048576) 16, Nat.mod (Nat.div v 16777216) 1048576, Nat.div v 17592186044416)
  pairMode := fun s a => get_pairMode (s * 144 + a)
  ovList := get_ovList
  ovMap := get_ovMap

/-- The shallow witness check of `LowerBounds.TropicFast` for the forbidden word `fid`. -/
noncomputable def checkCegar (cert : TropicCert) (fid : Nat) : Bool :=
  force (cegarPacked fid) fun x =>
    fastWitness cert.k (fun i => cert.symInfo (x / 256 ^ i % 256)) (get_cegarLen fid) (cert.cegarWit fid)

theorem cegar_of_check {fid : Nat} (h : checkCegar cert fid = true) :
    checkWitness cert.k (expandWord cert.symInfo (cert.cegarForb fid)) (cert.cegarWit fid) = true := by
  rw [checkCegar, force_eq] at h
  exact checkWitness_of_packed h

end SuperpermLowerBounds.Tropic.TropicS13
