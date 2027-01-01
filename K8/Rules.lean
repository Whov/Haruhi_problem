import K8.Walk

/-! The three searches: stretches in the rest, going on to the right, going on to the left. -/
namespace K8
open SuperpermLowerBounds Hunter PreimageChain IntervalBound
set_option exponentiation.threshold 40000
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

theorem pk_bit {W m : Nat} {f : Nat → Nat} (h : ∀ i < m, f i < 2^W) {k e : Nat} (hk : k < m) (he : e < W) :
    (pk W m f).testBit (W*k+e) = (f k).testBit e := by
  have d := dig_pk h hk
  rw [← d, dig, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
  simp [he, Nat.add_comm]

theorem code_u {s : State} (h : s.Fits) : cnt s.code = s.u := by
  change (s.code >>> 32) &&& (2^20-1) = s.u
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow]
  have := h.u; have := h.y
  unfold State.code
  norm_num at *
  omega

theorem rep7 (m : Nat) : m * 270549121 = pk 7 5 (fun _ => m) := by
  simp only [pk]; ring

/-- masks made of five equal groups of seven bits and a top bit -/
theorem group_bit {m t k e : Nat} (hm : m < 2^7) (hk : k < 5) (he : e < 7) :
    ((m * 270549121 + 2^35 * t) * 65536).testBit (16+(7*k+e)) = m.testBit e := by
  have lt : m * 270549121 < 2^35 := by norm_num at hm ⊢; omega
  rw [show (65536:Nat) = 2^16 by rfl, Nat.mul_comm, Nat.testBit_two_pow_mul, Nat.add_sub_cancel_left,
    Nat.add_comm (m * _), Nat.testBit_two_pow_mul_add _ lt, if_pos (by omega), rep7, pk_bit (fun _ _ => hm) hk he]
  simp
theorem group_top {m t : Nat} (hm : m < 2^7) : ((m * 270549121 + 2^35 * t) * 65536).testBit (16+35) = t.testBit 0 := by
  have lt : m * 270549121 < 2^35 := by norm_num at hm ⊢; omega
  rw [show (65536:Nat) = 2^16 by rfl, Nat.mul_comm, Nat.testBit_two_pow_mul, Nat.add_sub_cancel_left,
    Nat.add_comm (m * _), Nat.testBit_two_pow_mul_add _ lt, if_neg (by omega)]
  simp

noncomputable def ruleN (PR kap G : Nat) : Rule := ⟨PR,kap,G,zero,zero,fun u _ => decide (u = 0),fun _ => true⟩
noncomputable def ruleR (PR kap G b g : Nat) : Rule :=
  ⟨PR,kap,G,rise,fall b,fun u e => decide (b*(6-e) < u+200 ∧ u+200 < 2^20),fun u => decide (g ≤ u)⟩
noncomputable def ruleL (PR kap G b : Nat) : Rule :=
  ⟨PR,kap,G,fall b,rise,fun v e => decide (200 ≤ v+b*(6-e)),fun _ => true⟩

theorem and_le52 {p a : Nat} (h : p < 2^52) : Nat.land p a < 2^52 := lt_of_le_of_lt Nat.and_le_left h

theorem filtN (PR kap G : Nat) : FiltOK (ruleN PR kap G) (fun p _ => p) := ⟨fun _ _ _ _ _ _ _ h _ => h, fun _ _ _ h _ => h, fun _ _ h => h⟩

theorem filtR (PR kap G : Nat) {b g : Nat} (hb : 0 < b) : FiltOK (ruleR PR kap G b g) (fun p S => Nat.land p (ev (cnt S) (mR b g))) := by
  have form : ∀ s : State, s.Fits → ∀ p, Nat.land p (ev (cnt s.code) (mR b g)) =
      p &&& (((128 - 2^(6 - (s.u+199)/b)) * 270549121 + 2^35 * (1 - (g - s.u))) * 65536) := by
    intro s h p
    rw [ev_eq, code_u h, Nat.mul_comm (2^35)]
    rfl
  have small : ∀ i, 128 - 2^(6-i) < 2^7 := fun i => by
    have : 0 < 2^(6-i) := by positivity
    norm_num
  refine ⟨?_,?_,fun p S h => and_le52 h⟩
  · intro s h p k e hk he bit al
    rw [form s h, Nat.testBit_and, bit, Bool.true_and, group_bit (small _) hk he]
    have al := (of_decide_eq_true al).1
    have q : 6 - e ≤ (s.u+199)/b := (Nat.le_div_iff_mul_le hb).mpr (by rw [Nat.mul_comm]; omega)
    have fin : ∀ i < 7, ∀ e < 7, i ≤ e → (128 - 2^i).testBit e = true := by decide
    exact fin _ (by omega) e he (by omega)
  · intro s h p bit f
    rw [form s h, Nat.testBit_and, bit, Bool.true_and, group_top (small _)]
    have f : g ≤ s.u := of_decide_eq_true f
    rw [Nat.sub_eq_zero_of_le f]
    decide

theorem setN {PR kap G : Nat} (hk : kap ≤ 8000) (hG : G ≤ 8000) (sm : Small NF PR) : Setup trF tsF (ruleN PR kap G) (fun p _ => p) where
  ok := tabF
  sm := sm
  kap := hk
  G := hG
  hd _ _ := by simp [ruleN, zero]
  filt := filtN _ _ _
  safe u e _ h := by
    have : u = 0 := of_decide_eq_true h
    subst this
    simp [ruleN, zero]

theorem setR {PR kap G b g : Nat} (hk : kap ≤ 8000) (hG : G ≤ 8000) (h0 : 0 < b) (hb : b ≤ 1000) (sm : Small NF PR) :
    Setup trF tsF (ruleR PR kap G b g) (fun p S => Nat.land p (ev (cnt S) (mR b g))) where
  ok := tabF
  sm := sm
  kap := hk
  G := hG
  hd e _ := by
    have : b*(6-e) ≤ 1000*6 := Nat.mul_le_mul hb (by omega)
    change b*(6-e) < _
    norm_num; omega
  filt := filtR _ _ _ h0
  safe u e _ h := by
    have := of_decide_eq_true h
    change b*(6-e) ≤ u + 200 ∧ u + 200 < _
    omega

/-! ### A slow search, for the few states on the left -/
noncomputable def slow (N : Net) (r : Rule) : Nat → Nat → Nat → Nat → Nat → Bool
  | 0, _, _, _, _ => false
  | n+1, U, u, z, y => and (or (r.fl u).not (Nat.ble z r.G))
      (all (fun k => ev (N.sc y k) fun x => all (fun e => ev (mk (N.bl x) e) fun m => ev (Nat.add z (ps r.PR (N.bl x) e)) fun w =>
        or (Nat.beq (Nat.land U m) 0).not (or (Nat.ble w r.kap) (or (r.al u e).not
          (ev (Nat.add U m) fun U' => ev (Nat.sub (Nat.add u (r.a e)) (r.d e)) fun u' => ev (Nat.sub w r.kap) fun z' => ev (N.ls x e) fun y' =>
            slow N r n U' u' z' y')))) 7) 5)

theorem slow_good {N : Net} {r : Rule} (n : Nat) : ∀ s : State, slow N r n s.used s.u s.z s.y = true → Good N r s := by
  induction n with
  | zero => intro s h; simp [slow] at h
  | succ n ih =>
    intro s h
    unfold slow at h
    obtain ⟨a,b⟩ := and_t.mp h
    refine Good.mk s ?_ ?_
    · intro f
      rcases or_t.mp a with q|q
      · have := not_t.mp q; rw [f] at this; contradiction
      · exact ble_t.mp q
    · intro k hk e he al
      obtain ⟨free,big,_,al⟩ := al
      have b := all_ok b k hk
      rw [ev_eq] at b
      have b := all_ok b e he
      simp only [ev_eq] at b
      have b := (or_t.mp b).resolve_left (by
        rw [show Nat.land s.used (mk (N.bl (N.sc s.y k)) e) = 0 from free]; decide)
      have b := (or_t.mp b).resolve_left (by
        intro q
        have := ble_t.mp q
        change s.z + ps r.PR (N.bl (N.sc s.y k)) e ≤ r.kap at this
        omega)
      have b := (or_t.mp b).resolve_left (by rw [al]; decide)
      exact ih (nextS N r s k e) b

end K8
