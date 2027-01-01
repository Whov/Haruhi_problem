import LowerBounds.NUpper




/-! Numbers cut into lanes. -/
namespace K8


/-- `m` lanes with the contents `f 0, f 1, ...`, lowest first. -/
def pk (W : Nat) : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | m+1, f => f 0 + 2^W * pk W m (fun i => f (i+1))

theorem pk_congr {W m : Nat} {f g : Nat → Nat} (h : ∀ i < m, f i = g i) : pk W m f = pk W m g := by
  induction m generalizing f g with
  | zero => rfl
  | succ m ih => rw [pk, pk, h 0 (by omega), ih (fun i hi => h (i+1) (by omega))]

theorem pk_lt {W m : Nat} {f : Nat → Nat} (h : ∀ i < m, f i < 2^W) : pk W m f < 2^(W*m) := by
  induction m generalizing f with
  | zero => simp [pk]
  | succ m ih =>
    have a := h 0 (by omega)
    have b := ih (f := fun i => f (i+1)) (fun i hi => h (i+1) (by omega))
    rw [pk, Nat.mul_succ, Nat.pow_add]
    nlinarith [Nat.pos_of_ne_zero (show 2^W ≠ 0 by positivity)]

theorem pk_add {W m : Nat} (f g : Nat → Nat) : pk W m (fun i => f i + g i) = pk W m f + pk W m g := by
  induction m generalizing f g with
  | zero => rfl
  | succ m ih => simp only [pk]; rw [ih (fun i => f (i+1)) (fun i => g (i+1))]; ring

theorem pk_mul {W m : Nat} (c : Nat) (f : Nat → Nat) : pk W m (fun i => c * f i) = c * pk W m f := by
  induction m generalizing f with
  | zero => rfl
  | succ m ih => simp only [pk]; rw [ih (fun i => f (i+1))]; ring

theorem pk_sub {W m : Nat} (f g : Nat → Nat) (h : ∀ i < m, g i ≤ f i) :
    pk W m (fun i => f i - g i) = pk W m f - pk W m g := by
  have e := pk_add (W := W) (m := m) (fun i => f i - g i) g
  have : pk W m (fun i => f i - g i + g i) = pk W m f := pk_congr (fun i hi => Nat.sub_add_cancel (h i hi))
  rw [this] at e
  omega

theorem pk_cat {W : Nat} (m n : Nat) (f : Nat → Nat) :
    pk W (m+n) f = pk W m f + 2^(W*m) * pk W n (fun i => f (m+i)) := by
  induction m generalizing f with
  | zero => simp [pk]
  | succ m ih =>
    rw [Nat.succ_add_eq_add_succ, show m + n.succ = (m+n)+1 by omega, pk, pk, ih (fun i => f (i+1))]
    have : (fun i => f (m + i + 1)) = fun i => f (m + 1 + i) := by funext i; congr 1; omega
    rw [this, Nat.mul_succ, Nat.pow_add]
    ring

theorem land_split {W a b x y : Nat} (ha : a < 2^W) (hb : b < 2^W) :
    (a + 2^W * x) &&& (b + 2^W * y) = (a &&& b) + 2^W * (x &&& y) := by
  apply Nat.eq_of_testBit_eq
  intro i
  have hab : a &&& b < 2^W := lt_of_le_of_lt Nat.and_le_left ha
  rw [Nat.testBit_and, Nat.add_comm a, Nat.add_comm b, Nat.add_comm (a &&& b),
    Nat.testBit_two_pow_mul_add _ ha, Nat.testBit_two_pow_mul_add _ hb, Nat.testBit_two_pow_mul_add _ hab]
  split <;> simp [Nat.testBit_and]

theorem pk_land {W m : Nat} (f g : Nat → Nat) (hf : ∀ i < m, f i < 2^W) (hg : ∀ i < m, g i < 2^W) :
    pk W m f &&& pk W m g = pk W m (fun i => f i &&& g i) := by
  induction m generalizing f g with
  | zero => simp [pk]
  | succ m ih =>
    simp only [pk]
    rw [land_split (hf 0 (by omega)) (hg 0 (by omega)),
      ih (fun i => f (i+1)) (fun i => g (i+1)) (fun i hi => hf _ (by omega)) (fun i hi => hg _ (by omega))]

/-- lane `e` of a number -/
def dig (W N e : Nat) : Nat := N / 2^(W*e) % 2^W

theorem dig_pk {W m : Nat} {f : Nat → Nat} (h : ∀ i < m, f i < 2^W) {e : Nat} (he : e < m) :
    dig W (pk W m f) e = f e := by
  induction m generalizing f e with
  | zero => omega
  | succ m ih =>
    have a := h 0 (by omega)
    cases e with
    | zero => simp [dig, pk, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt a]
    | succ e =>
      have := ih (f := fun i => f (i+1)) (fun i hi => h (i+1) (by omega)) (e := e) (by omega)
      rw [← this, dig, dig, pk, Nat.mul_succ, Nat.add_comm (W*e), Nat.pow_add, ← Nat.div_div_eq_div_mul,
        Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt a, Nat.zero_add]

/-- the lane is cut out by a mask and a division -/
theorem cut_dig (W N e : Nat) : (N &&& (2^(W*e) * (2^W-1))) / 2^(W*e) = dig W N e := by
  rw [← Nat.shiftRight_eq_div_pow, Nat.shiftRight_and_distrib, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
    Nat.mul_div_cancel_left _ (by positivity), Nat.and_two_pow_sub_one_eq_mod, dig]

/-- Flags at bit 106 of every lane become adjacent bits. -/
theorem flags {m : Nat} (hm : m ≤ 36) (f : Nat → Nat) (hf : ∀ i < m, f i ≤ 1) :
    2^16 * pk 107 m (fun i => f i * 2^106) % (2^53-1) = 2^16 * pk 1 m f := by
  have small : 2^16 * pk 1 m f < 2^53 - 1 := by
    have := pk_lt (W := 1) (m := m) (f := f) (fun i hi => by have := hf i hi; omega)
    have : 2^(1*m) ≤ 2^36 := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have key : ∀ m (f : Nat → Nat), pk 107 m (fun i => f i * 2^106) ≡ pk 1 m f [MOD 2^53-1] := by
    intro m
    induction m with
    | zero => intro f; rfl
    | succ m ih =>
      intro f
      simp only [pk]
      have a : (2^106 : Nat) ≡ 1 [MOD 2^53-1] := by unfold Nat.ModEq; decide +kernel
      have b : (2^107 : Nat) ≡ 2 [MOD 2^53-1] := by unfold Nat.ModEq; decide +kernel
      have := ih (fun i => f (i+1))
      have c := (Nat.ModEq.mul_left (f 0) a).add (b.mul this)
      simpa using c
  have := (key m f).mul_left (2^16)
  unfold Nat.ModEq at this
  rw [this, Nat.mod_eq_of_lt small]

theorem bit_pk {m : Nat} (f : Nat → Nat) (hf : ∀ i < m, f i ≤ 1) {e : Nat} (he : e < m) :
    (pk 1 m f).testBit e = decide (f e = 1) := by
  have := dig_pk (W := 1) (m := m) (f := f) (fun i hi => by have := hf i hi; omega) he
  rw [Nat.testBit_eq_decide_div_mod_eq]
  unfold dig at this
  simp only [Nat.one_mul, Nat.pow_one] at this
  rw [this]

/-- The lowest set bit, found with a greatest common divisor. -/
theorem low_bit {c N : Nat} (h0 : c ≠ 0) (h : c < 2^N) :
    ∃ e < N, Nat.gcd c (2^N) = 2^e ∧ c.testBit e = true ∧
      ∀ j, (c - 2^e).testBit j = (c.testBit j && decide (j ≠ e)) := by
  obtain ⟨e,he,g⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (Nat.gcd_dvd_right c (2^N))
  have d : 2^e ∣ c := by rw [← g]; exact Nat.gcd_dvd_left _ _
  obtain ⟨r,hr⟩ := d
  have lt : e < N := by
    by_contra no
    have : e = N := by omega
    subst this
    have : 1 ≤ r := Nat.pos_of_ne_zero (fun z => h0 (by rw [hr, z, Nat.mul_zero]))
    nlinarith
  have odd : r % 2 = 1 := by
    by_contra no
    obtain ⟨s,hs⟩ : 2 ∣ r := by omega
    have a : 2^(e+1) ∣ c := ⟨s, by rw [hr, hs, Nat.pow_succ]; ring⟩
    have b : 2^(e+1) ∣ Nat.gcd c (2^N) := Nat.dvd_gcd a (Nat.pow_dvd_pow 2 lt)
    rw [g] at b
    have := Nat.le_of_dvd (by positivity) b
    rw [Nat.pow_succ] at this
    have : 0 < 2^e := by positivity
    omega
  refine ⟨e,lt,g,?_,?_⟩
  · rw [hr, Nat.testBit_two_pow_mul]
    simp [Nat.testBit_zero, odd]
  · intro j
    have e1 : c - 2^e = 2^e * (r-1) := by rw [hr, Nat.mul_sub, Nat.mul_one]
    rw [e1, hr, Nat.testBit_two_pow_mul, Nat.testBit_two_pow_mul]
    by_cases hj : j = e
    · subst hj
      have : (r-1) % 2 = 0 := by omega
      simp [Nat.testBit_zero, this]
    · by_cases ge : e ≤ j
      · have : j - e = (j - e - 1) + 1 := by omega
        rw [this, Nat.testBit_succ, Nat.testBit_succ, show (r-1)/2 = r/2 by omega]
        simp [ge, hj]
      · simp [ge]

theorem add_or (a : Nat) : ∀ b, a &&& b = 0 → a + b = a ||| b := by
  induction a using Nat.strong_induction_on with
  | _ a ih =>
    intro b h
    by_cases z : a = 0
    · subst z; simp
    have i := ih (a/2) (by omega) (b/2) (by rw [← Nat.and_div_two, h])
    have p : (a &&& b) % 2 = 0 := by rw [h]
    rw [← Nat.or_div_two] at i
    have t0 := Nat.or_mod_two_eq_one (a := a) (b := b)
    have t1 := Nat.and_mod_two_eq_one (a := a) (b := b)
    omega

/-- Digits of `D` bits without a common bit: the remainder modulo `2^D - 1` puts them on top of each other. -/
theorem fold {D q0 : Nat} (h0 : q0 < D) (N : Nat)
    (inj : ∀ p p', N.testBit p = true → N.testBit p' = true → p % D = p' % D → p = p')
    (gap : ∀ p, N.testBit p = true → p % D ≠ q0) :
    ∀ q, (N % (2^D-1)).testBit q = true ↔ ∃ p, N.testBit p = true ∧ p % D = q := by
  have key : ∃ F, F < 2^D - 1 ∧ N ≡ F [MOD 2^D-1] ∧ ∀ q, F.testBit q = true ↔ ∃ p, N.testBit p = true ∧ p % D = q := by
    induction N using Nat.strong_induction_on with
    | _ N ih =>
      have two : 2 ≤ 2^D := by
        calc 2 = 2^1 := rfl
          _ ≤ 2^D := Nat.pow_le_pow_right (by decide) (by omega)
      by_cases z : N = 0
      · subst z
        exact ⟨0, by omega, rfl, by simp⟩
      have bit : ∀ p, (N / 2^D).testBit p = N.testBit (p + D) := fun p => by rw [Nat.testBit_div_two_pow]
      obtain ⟨F,lt,eq,bits⟩ := ih (N / 2^D) (Nat.div_lt_self (by omega) (by omega))
        (by
          intro p p' a b e
          rw [bit] at a b
          have := inj _ _ a b (by rw [Nat.add_mod_right, Nat.add_mod_right, e])
          omega)
        (by
          intro p a
          rw [bit] at a
          have := gap _ a
          rwa [Nat.add_mod_right] at this)
      have low : ∀ q, (N % 2^D).testBit q = true ↔ q < D ∧ N.testBit q = true := by
        intro q; rw [Nat.testBit_mod_two_pow]; simp
      have dis : N % 2^D &&& F = 0 := by
        apply Nat.eq_of_testBit_eq
        intro q
        rw [Nat.testBit_and, Nat.zero_testBit]
        by_contra no
        simp only [Bool.not_eq_false, Bool.and_eq_true] at no
        obtain ⟨a,b⟩ := no
        obtain ⟨p,c,e⟩ := (bits q).mp b
        rw [bit] at c
        have a := (low q).mp a
        have := inj _ _ a.2 c (by rw [Nat.add_mod_right, e, Nat.mod_eq_of_lt a.1])
        omega
      have sum := add_or _ _ dis
      have all : ∀ q, (N % 2^D + F).testBit q = true ↔ ∃ p, N.testBit p = true ∧ p % D = q := by
        intro q
        rw [sum, Nat.testBit_or, Bool.or_eq_true, low, bits]
        constructor
        · rintro (⟨a,b⟩|⟨p,a,b⟩)
          · exact ⟨q,b,Nat.mod_eq_of_lt a⟩
          · rw [bit] at a
            exact ⟨_,a,by rw [Nat.add_mod_right, b]⟩
        · rintro ⟨p,a,b⟩
          by_cases s : p < D
          · rw [Nat.mod_eq_of_lt s] at b
            subst b
            exact Or.inl ⟨s,a⟩
          · refine Or.inr ⟨p-D,?_,?_⟩
            · rw [bit, Nat.sub_add_cancel (by omega)]; exact a
            · rw [← b, ← Nat.add_mod_right (p-D), Nat.sub_add_cancel (by omega)]
      refine ⟨N % 2^D + F, ?_, ?_, all⟩
      · have b1 : N % 2^D + F < 2^D := by
          rw [sum]
          exact Nat.or_lt_two_pow (Nat.mod_lt _ (by omega)) (by omega)
        by_contra no
        have e : N % 2^D + F = 2^D - 1 := by omega
        have t := (all q0).mp (by rw [e, Nat.testBit_two_pow_sub_one]; simpa using h0)
        obtain ⟨p,a,b⟩ := t
        exact gap p a b
      · have e : N = N % 2^D + 2^D * (N / 2^D) := (Nat.mod_add_div N (2^D)).symm
        have o : 2^D ≡ 1 [MOD 2^D-1] := by
          have : 2^D = 1 + (2^D-1) := by omega
          unfold Nat.ModEq
          generalize 2^D - 1 = X at *
          rw [this, Nat.add_mod_right]
        have := (Nat.ModEq.refl (N % 2^D)).add (o.mul eq)
        rw [Nat.one_mul] at this
        rw [← e] at this
        exact this
  obtain ⟨F,lt,eq,bits⟩ := key
  unfold Nat.ModEq at eq
  rw [eq, Nat.mod_eq_of_lt lt]
  exact bits

/-- lanes `k, k+1, ...` -/
theorem pk_shift {W k m n : Nat} {f : Nat → Nat} (h : ∀ i < k + m + n, f i < 2^W) :
    (pk W (k+m+n) f >>> (W*k)) &&& (2^(W*m)-1) = pk W m (fun i => f (k+i)) := by
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow, Nat.add_assoc, pk_cat,
    Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt (pk_lt fun i hi => h i (by omega)), Nat.zero_add, pk_cat,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (pk_lt fun i hi => h (k+i) (by omega))]

theorem pk_one (W c m : Nat) : c * pk W m (fun _ => 1) = pk W m (fun _ => c) := by
  rw [← pk_mul]; simp

theorem pk_top (W : Nat) (n : Nat) (f : Nat → Nat) (a : Nat) :
    pk W n f + 2^(W*n) * a = pk W (n+1) (fun i => if i < n then f i else a) := by
  rw [pk_cat]
  rw [pk_congr (W := W) (m := n) (f := fun i => if i < n then f i else a) (g := f) (fun i hi => if_pos hi)]
  simp [pk]

end K8
