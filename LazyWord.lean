import LazyFast
import GapSound

/-!
# The 64-bit functions of `LazyFast.lean` agree with those on natural numbers
-/

namespace SuperpermLowerBounds.Tropic.Lazy

open LazyEval

theorem pw_vals : GapEval.pw 0 = 1 ∧ GapEval.pw 1 = 16 ∧ GapEval.pw 2 = 256 ∧ GapEval.pw 3 = 4096 ∧
    GapEval.pw 4 = 65536 ∧ GapEval.pw 5 = 1048576 ∧ GapEval.pw 6 = 16777216 ∧ GapEval.pw 7 = 268435456 ∧
    GapEval.pw 8 = 4294967296 ∧ GapEval.pw 9 = 68719476736 ∧ GapEval.pw 10 = 1099511627776 := by
  simp only [Gap.gpw_eq]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem and_low (x : Nat) (n : Nat) : x &&& (2 ^ n - 1) = x % 2 ^ n := Nat.and_two_pow_sub_one_eq_mod x n

theorem fin11_spec {y last : UInt64} (hy : y.toNat < 1099511627776) (hl : last.toNat < 16) :
    (fin11 y last).toNat = y.toNat % 4294967296 * 4096 + (y.toNat / 4294967296 % 16 * 256 + y.toNat / 68719476736 * 16
      + last.toNat) := by
  unfold fin11
  have h1 := and_low y.toNat 32
  have h2 := and_low (y.toNat / 4294967296) 4
  simp only [UInt64.toNat_add, UInt64.toNat_shiftLeft, UInt64.toNat_shiftRight, UInt64.toNat_and,
    UInt64.toNat_ofNat, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, Nat.reducePow, Nat.reduceMod, Nat.reduceSub] at h1 h2 ⊢
  rw [h1, h2]
  omega

theorem w3_eq (y last : Nat) (hy : y < 1099511627776) (hl : last < 16) :
    GapEval.w3Code 11 ((y * 16 + last) % 16 * GapEval.pw 10 + (y * 16 + last) / 16) 4 =
      y % 4294967296 * 4096 + (y / 4294967296 % 16 * 256 + y / 68719476736 * 16 + last) := by
  obtain ⟨_, _, _, _, _, _, _, _, h8, h9, h10⟩ := pw_vals
  have e1 : (y * 16 + last) % 16 = last := by omega
  have e2 : (y * 16 + last) / 16 = y := by omega
  rw [e1, e2]
  unfold GapEval.w3Code
  simp only [Nat.reduceSub, h8, h9, h10]
  have e3 : (last * 1099511627776 + y) / 1099511627776 = last := by omega
  have e4 : (last * 1099511627776 + y) / 68719476736 % 16 = y / 68719476736 := by omega
  have e5 : (last * 1099511627776 + y) / 4294967296 % 16 = y / 4294967296 % 16 := by omega
  have e6 : (last * 1099511627776 + y) % 4294967296 = y % 4294967296 := by omega
  rw [e3, e4, e5, e6]

theorem step_spec {c : UInt64} (hc : c.toNat < 17592186044416) :
    ((step2 c).toNat = GapEval.stepPiece 11 2 4 c.toNat ∧ (step2 c).toNat < 17592186044416) ∧
    ((step1 c).toNat = GapEval.stepPiece 11 1 4 c.toNat ∧ (step1 c).toNat < 17592186044416) ∧
    ((step0 c).toNat = GapEval.stepPiece 11 0 4 c.toNat ∧ (step0 c).toNat < 17592186044416) := by
  obtain ⟨_, _, h2, h3, _, _, _, h7, h8, h9, h10⟩ := pw_vals
  obtain ⟨_, h1, _⟩ := pw_vals
  have hl : (c &&& 15).toNat = c.toNat % 16 := by
    have := and_low c.toNat 4
    simpa only [UInt64.toNat_and, UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod, Nat.reduceSub] using this
  have a2 := and_low (c.toNat / 16) 12
  have a1 := and_low (c.toNat / 16) 8
  have a0 := and_low (c.toNat / 16) 4
  simp only [Nat.reducePow, Nat.reduceSub] at a2 a1 a0
  refine ⟨?_, ?_, ?_⟩
  · have hy : ((((c >>> 4) &&& 0xfff) <<< 28) + ((c >>> 4) >>> 12)).toNat =
        c.toNat / 16 % 4096 * 268435456 + c.toNat / 16 / 4096 := by
      simp only [UInt64.toNat_add, UInt64.toNat_shiftLeft, UInt64.toNat_shiftRight, UInt64.toNat_and,
        UInt64.toNat_ofNat, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, Nat.reducePow, Nat.reduceMod]
      rw [a2]; omega
    have h := fin11_spec (y := (((c >>> 4) &&& 0xfff) <<< 28) + ((c >>> 4) >>> 12)) (last := c &&& 15)
      (by rw [hy]; omega) (by rw [hl]; omega)
    have hs : (step2 c).toNat = _ := h
    rw [hs, hy, hl]
    refine ⟨?_, by omega⟩
    unfold GapEval.stepPiece GapEval.pieceAdvance GapEval.rotl
    simp only [Nat.reduceSub, h7, h3]
    rw [w3_eq _ _ (by omega) (by omega)]
  · have hy : ((((c >>> 4) &&& 0xff) <<< 32) + ((c >>> 4) >>> 8)).toNat =
        c.toNat / 16 % 256 * 4294967296 + c.toNat / 16 / 256 := by
      simp only [UInt64.toNat_add, UInt64.toNat_shiftLeft, UInt64.toNat_shiftRight, UInt64.toNat_and,
        UInt64.toNat_ofNat, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, Nat.reducePow, Nat.reduceMod]
      rw [a1]; omega
    have h := fin11_spec (y := (((c >>> 4) &&& 0xff) <<< 32) + ((c >>> 4) >>> 8)) (last := c &&& 15)
      (by rw [hy]; omega) (by rw [hl]; omega)
    have hs : (step1 c).toNat = _ := h
    rw [hs, hy, hl]
    refine ⟨?_, by omega⟩
    unfold GapEval.stepPiece GapEval.pieceAdvance GapEval.rotl
    simp only [Nat.reduceSub, h8, h2]
    rw [w3_eq _ _ (by omega) (by omega)]
  · have hy : ((((c >>> 4) &&& 0xf) <<< 36) + ((c >>> 4) >>> 4)).toNat =
        c.toNat / 16 % 16 * 68719476736 + c.toNat / 16 / 16 := by
      simp only [UInt64.toNat_add, UInt64.toNat_shiftLeft, UInt64.toNat_shiftRight, UInt64.toNat_and,
        UInt64.toNat_ofNat, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, Nat.reducePow, Nat.reduceMod]
      rw [a0]; omega
    have h := fin11_spec (y := (((c >>> 4) &&& 0xf) <<< 36) + ((c >>> 4) >>> 4)) (last := c &&& 15)
      (by rw [hy]; omega) (by rw [hl]; omega)
    have hs : (step0 c).toNat = _ := h
    rw [hs, hy, hl]
    refine ⟨?_, by omega⟩
    unfold GapEval.stepPiece GapEval.pieceAdvance GapEval.rotl
    simp only [Nat.reduceSub, h9, h1]
    rw [w3_eq _ _ (by omega) (by omega)]

theorem place1U_spec : ∀ (n : Nat) (c p : UInt64), p.toNat + 4 * n < 64 →
    (place1U n c p).toNat = p.toNat + 4 * place1 n c.toNat
  | 0, c, p, _ => by simp [place1U, place1]
  | n + 1, c, p, h => by
    have hl : (c &&& 15).toNat = c.toNat % 16 := by
      have := and_low c.toNat 4
      simpa only [UInt64.toNat_and, UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod, Nat.reduceSub] using this
    have hb : (c &&& 15 == 1) = (c.toNat % 16 == 1) := by
      rw [← hl, Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq, ← UInt64.toNat_inj]; rfl
    unfold place1U place1
    rw [hb]
    split_ifs
    · rfl
    · have hp : (p + 4).toNat = p.toNat + 4 := by
        rw [UInt64.toNat_add]; simp only [UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod]; omega
      have hc : (c >>> 4).toNat = c.toNat / 16 := by
        simp only [UInt64.toNat_shiftRight, UInt64.toNat_ofNat, Nat.shiftRight_eq_div_pow, Nat.reducePow, Nat.reduceMod]
      rw [place1U_spec n _ _ (by omega), hp, hc]; omega

theorem place1_le : ∀ n c : Nat, place1 n c ≤ n
  | 0, _ => by simp [place1]
  | n + 1, c => by unfold place1; have := place1_le n (c / 16); split_ifs <;> omega

theorem fold_eq (v l A B : Nat) (hAB : A * B = 1099511627776) (hv : v < 1099511627776) (hl : l < 16) :
    (((v % A * B % 18446744073709551616 + v / A) % 18446744073709551616 * 16) % 18446744073709551616 + l) %
      18446744073709551616 = (v % A * B + v / A) * 16 + l := by
  have hA : 0 < A := by rcases Nat.eq_zero_or_pos A with h | h <;> simp_all
  have h1 : v / A < B := Nat.div_lt_of_lt_mul (by omega)
  have h2 : v % A + 1 ≤ A := Nat.mod_lt _ hA
  have h3 : v % A * B + B ≤ A * B := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ h2
  omega

set_option maxHeartbeats 2000000 in
set_option linter.unusedSimpArgs false in
theorem keyU_spec {x : UInt64} (hx : x.toNat < 17592186044416) : (keyU x).toNat = key 11 x.toNat := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := pw_vals
  have hu : (x >>> 4).toNat = x.toNat / 16 := by
    simp only [UInt64.toNat_shiftRight, UInt64.toNat_ofNat, Nat.shiftRight_eq_div_pow, Nat.reducePow, Nat.reduceMod]
  have hl : (x &&& 15).toNat = x.toNat % 16 := by
    have := and_low x.toNat 4
    simpa only [UInt64.toNat_and, UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod, Nat.reduceSub] using this
  have hp := place1U_spec 9 (x >>> 4) 0 (by simp)
  have hj := place1_le 9 (x.toNat / 16)
  rw [hu] at hp
  unfold keyU key
  simp only [Nat.reduceSub]
  generalize place1U 9 (x >>> 4) 0 = p at hp ⊢
  generalize place1 9 (x.toNat / 16) = j at hp hj ⊢
  generalize hu' : x >>> 4 = u at hu ⊢
  have hp' : p = UInt64.ofNat (4 * j) := by
    rw [← UInt64.toNat_inj, hp]; simp; omega
  subst hp'
  have key : ∀ m : Nat, x.toNat / 16 &&& (2 ^ m - 1) = x.toNat / 16 % 2 ^ m := fun m => and_low _ m
  unfold GapEval.pieceAdvance GapEval.rotl
  have e1 := key 4; have e2 := key 8; have e3 := key 12; have e4 := key 16; have e5 := key 20
  have e6 := key 24; have e7 := key 28; have e8 := key 32; have e9 := key 36; have e10 := key 40
  simp only [Nat.reducePow, Nat.reduceSub] at e1 e2 e3 e4 e5 e6 e7 e8 e9 e10
  interval_cases j <;>
  · simp only [Nat.reduceSub, Nat.reduceMul, Nat.reduceAdd, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]
    simp only [UInt64.toNat_add, UInt64.toNat_sub, UInt64.toNat_shiftLeft, UInt64.toNat_shiftRight, UInt64.toNat_and,
      UInt64.toNat_ofNat, UInt64.toNat_ofNat', UInt64.reduceOfNat, UInt64.toNat_one, UInt64.toNat_zero, Nat.zero_add, Nat.sub_zero, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, Nat.reducePow, Nat.reduceMod, Nat.reduceMul,
      Nat.reduceAdd, Nat.reduceSub, Nat.one_mul, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, hl, hu]
    exact fold_eq _ _ _ _ (by norm_num) (by omega) (by omega)

end SuperpermLowerBounds.Tropic.Lazy
