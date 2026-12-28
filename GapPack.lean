import Mathlib.Tactic

/-!
# Lists of numbers packed into one number

A list of numbers below `2 ^ 40` is written as one number, 40 bits for each entry. Then one
operation on large numbers compares or adds whole lists, and a kernel does it in one step.
-/

namespace GapPack

/-- Bits of an entry. -/
abbrev W : Nat := 40

theorem beqN (a b : Nat) : (Nat.beq a b = true) = (a = b) :=
  propext ⟨Nat.eq_of_beq_eq_true, fun h => by subst h; exact Nat.beq_refl a⟩

/-- Entry `j` of `x`. -/
def fld (x j : Nat) : Nat := (x >>> (40 * j)) % 2 ^ 40

/-- The entries `a, …, a + n - 1` of `x`. -/
def slice (x a n : Nat) : Nat := (x >>> (40 * a)) % 2 ^ (40 * n)

/-- The number with the entries `f 0, …, f (n - 1)`. -/
def pack : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => f 0 + 2 ^ 40 * pack n fun j => f (j + 1)

/-- `n` ones. -/
def ones (n : Nat) : Nat := (2 ^ (40 * n) - 1) / (2 ^ 40 - 1)

theorem fld_lt (x j : Nat) : fld x j < 2 ^ 40 := Nat.mod_lt _ (by positivity)

theorem pack_ext {n : Nat} {f g : Nat → Nat} (h : ∀ j < n, f j = g j) : pack n f = pack n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih => simp only [pack]; rw [h 0 (by omega), ih fun j hj => h (j + 1) (by omega)]

theorem slice_eq_pack (x a n : Nat) : slice x a n = pack n fun j => fld x (a + j) := by
  induction n generalizing a with
  | zero => simp [slice, pack, Nat.mod_one]
  | succ n ih =>
    have h1 := ih (a + 1)
    simp only [pack, Nat.add_zero]
    have h2 : (fun j => fld x (a + (j + 1))) = fun j => fld x (a + 1 + j) := by
      funext j; congr 1; omega
    rw [h2, ← h1]
    unfold slice fld
    have h3 : x >>> (40 * (a + 1)) = (x >>> (40 * a)) / 2 ^ 40 := by
      rw [Nat.mul_add, Nat.shiftRight_add, Nat.shiftRight_eq_div_pow _ (40 * 1)]
    rw [h3, show 40 * (n + 1) = 40 + 40 * n by ring, Nat.pow_add, Nat.mod_mul]

theorem fld_slice {x a n j : Nat} (h : j < n) : fld (slice x a n) j = fld x (a + j) := by
  unfold fld slice
  rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
    show 40 * n = 40 * j + 40 * (n - j) by rw [← Nat.mul_add]; congr 1; omega, Nat.pow_add,
    Nat.mod_mul_right_div_self, Nat.div_div_eq_div_mul, ← Nat.pow_add, ← Nat.mul_add]
  exact Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by omega))

theorem fld_eq_of_slice {x y a b n : Nat} (h : slice x a n = slice y b n) {j : Nat} (hj : j < n) :
    fld x (a + j) = fld y (b + j) := by
  rw [← fld_slice hj, h, fld_slice hj]

theorem pack_add (n : Nat) (f g : Nat → Nat) : pack n f + pack n g = pack n fun j => f j + g j := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih => simp only [pack]; rw [← ih]; ring

theorem mul_pack (n c : Nat) (f : Nat → Nat) : c * pack n f = pack n fun j => c * f j := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih => simp only [pack]; rw [← ih]; ring

theorem ones_eq (n : Nat) : ones n = pack n fun _ => 1 := by
  have h : ∀ n, pack n (fun _ => 1) * (2 ^ 40 - 1) + 1 = 2 ^ (40 * n) := by
    intro n
    induction n with
    | zero => simp [pack]
    | succ n ih =>
      have h3 : 2 ^ (40 * (n + 1)) = 2 ^ 40 * 2 ^ (40 * n) := by rw [← Nat.pow_add]; congr 1; ring
      simp only [pack]
      rw [h3, ← ih]
      obtain ⟨M, hM⟩ : ∃ M, (2 : Nat) ^ 40 = M + 1 := ⟨2 ^ 40 - 1, by norm_num⟩
      rw [hM, Nat.add_sub_cancel]; ring
  unfold ones
  rw [← h n, Nat.add_sub_cancel]
  exact Nat.mul_div_cancel _ (by norm_num)

theorem pack_mod (n : Nat) (f : Nat → Nat) (h : f 0 < 2 ^ 40) : pack (n + 1) f % 2 ^ 40 = f 0 := by
  simp only [pack]; rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h]

theorem pack_div (n : Nat) (f : Nat → Nat) (h : f 0 < 2 ^ 40) :
    pack (n + 1) f / 2 ^ 40 = pack n fun j => f (j + 1) := by
  simp only [pack]; rw [Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt h, Nat.zero_add]

theorem land_mod (x y k : Nat) : (x &&& y) % 2 ^ k = x % 2 ^ k &&& y % 2 ^ k := Nat.and_mod_two_pow

theorem land_div (x y k : Nat) : (x &&& y) / 2 ^ k = x / 2 ^ k &&& y / 2 ^ k := Nat.and_div_two_pow

/-- If the high bits of `y` are zero, `y` is small. -/
theorem lt_of_land {y k : Nat} (hk : k ≤ 40) (hy : y < 2 ^ 40) (h : y &&& (2 ^ 40 - 2 ^ k) = 0) : y < 2 ^ k := by
  have h1 := land_div y (2 ^ 40 - 2 ^ k) k
  have h3 : (2 ^ 40 - 2 ^ k) / 2 ^ k = 2 ^ (40 - k) - 1 := by
    have : (2 : Nat) ^ 40 = 2 ^ k * 2 ^ (40 - k) := by rw [← Nat.pow_add]; congr 1; omega
    rw [this]
    have h4 : 2 ^ k * 2 ^ (40 - k) - 2 ^ k = 2 ^ k * (2 ^ (40 - k) - 1) := by rw [Nat.mul_sub, Nat.mul_one]
    rw [h4, Nat.mul_div_cancel_left _ (by positivity)]
  rw [h, Nat.zero_div, h3, Nat.and_two_pow_sub_one_eq_mod] at h1
  have h5 : y / 2 ^ k < 2 ^ (40 - k) := by
    rw [Nat.div_lt_iff_lt_mul (by positivity), ← Nat.pow_add]
    exact lt_of_lt_of_le hy (Nat.pow_le_pow_right (by norm_num) (by omega))
  rw [Nat.mod_eq_of_lt h5] at h1
  exact (Nat.div_eq_zero_iff_lt (by positivity)).mp h1.symm

/-- The high bits of every entry are zero. -/
def small (k n x : Nat) : Bool := Nat.beq (Nat.land x ((2 ^ 40 - 2 ^ k) * ones n)) 0

theorem small_aux {k n : Nat} (hk : k ≤ 40) {f : Nat → Nat} (hf : ∀ j < n, f j < 2 ^ 40)
    (h : pack n f &&& pack n (fun _ => (2 ^ 40 - 2 ^ k) * 1) = 0) : ∀ j < n, f j < 2 ^ k := by
  have hm : (2 ^ 40 - 2 ^ k) * 1 < 2 ^ 40 := by
    have : 0 < 2 ^ k := by positivity
    omega
  induction n generalizing f with
  | zero => intro j hj; omega
  | succ n ih' =>
    intro j hj
    have h1 := land_mod (pack (n + 1) f) (pack (n + 1) fun _ => (2 ^ 40 - 2 ^ k) * 1) 40
    have h2 := land_div (pack (n + 1) f) (pack (n + 1) fun _ => (2 ^ 40 - 2 ^ k) * 1) 40
    rw [h, pack_mod _ _ (hf 0 (by omega)), pack_mod _ _ hm, Nat.mul_one] at h1
    rw [h, pack_div _ _ (hf 0 (by omega)), pack_div _ _ hm, Nat.zero_div] at h2
    cases j with
    | zero => exact lt_of_land hk (hf 0 (by omega)) (by simpa using h1.symm)
    | succ j => exact ih' (fun j hj => hf (j + 1) (by omega)) h2.symm j (by omega)

theorem small_spec {k n : Nat} (hk : k ≤ 40) {f : Nat → Nat} (hf : ∀ j < n, f j < 2 ^ 40)
    (h : small k n (pack n f) = true) : ∀ j < n, f j < 2 ^ k := by
  unfold small at h
  have h := Nat.eq_of_beq_eq_true h
  change pack n f &&& _ = 0 at h
  rw [ones_eq, mul_pack] at h
  exact small_aux hk hf h

/-- One subtraction compares all entries. -/
def leAll (n A B : Nat) : Bool := Nat.ble A B && small 39 n (Nat.sub B A)

theorem leAll_aux {n : Nat} {f g : Nat → Nat} (D : Nat) (hf : ∀ j < n, f j < 2 ^ 39)
    (hg : ∀ j < n, g j < 2 ^ 40) (hD : pack n g = pack n f + D)
    (h3 : D &&& pack n (fun _ => (2 ^ 40 - 2 ^ 39) * 1) = 0) : ∀ j < n, f j ≤ g j := by
  induction n generalizing f g D with
  | zero => intro j hj; omega
  | succ n ih =>
    have e1 := land_mod D (pack (n + 1) fun _ => (2 ^ 40 - 2 ^ 39) * 1) 40
    have e2 := land_div D (pack (n + 1) fun _ => (2 ^ 40 - 2 ^ 39) * 1) 40
    rw [h3, pack_mod _ _ (by norm_num), Nat.mul_one] at e1
    rw [h3, pack_div _ _ (by norm_num), Nat.zero_div] at e2
    have e3 : D % 2 ^ 40 < 2 ^ 39 := lt_of_land (by norm_num) (Nat.mod_lt _ (by positivity)) (by simpa using e1.symm)
    have f0 := hf 0 (by omega)
    have g0 := hg 0 (by omega)
    have e4 : pack (n + 1) g % 2 ^ 40 = (pack (n + 1) f + D) % 2 ^ 40 := by rw [hD]
    have e5 : pack (n + 1) g / 2 ^ 40 = (pack (n + 1) f + D) / 2 ^ 40 := by rw [hD]
    rw [pack_mod _ _ g0] at e4
    rw [pack_div _ _ g0] at e5
    have e6 : pack (n + 1) f + D = (f 0 + D % 2 ^ 40) + 2 ^ 40 * (pack n (fun j => f (j + 1)) + D / 2 ^ 40) := by
      simp only [pack]; have := Nat.mod_add_div D (2 ^ 40); rw [Nat.mul_add]; omega
    have e7 : f 0 + D % 2 ^ 40 < 2 ^ 40 := by omega
    rw [e6, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt e7] at e4
    rw [e6, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt e7, Nat.zero_add] at e5
    intro j hj
    cases j with
    | zero => omega
    | succ j => exact ih (D / 2 ^ 40) (fun j hj => hf (j + 1) (by omega)) (fun j hj => hg (j + 1) (by omega)) e5 e2.symm j (by omega)

theorem leAll_spec {n : Nat} {f g : Nat → Nat} (hf : ∀ j < n, f j < 2 ^ 39) (hg : ∀ j < n, g j < 2 ^ 40)
    (h : leAll n (pack n f) (pack n g) = true) : ∀ j < n, f j ≤ g j := by
  unfold leAll at h
  rw [Bool.and_eq_true] at h
  have h1 := Nat.le_of_ble_eq_true h.1
  have h3 := h.2
  unfold small at h3
  have h4 := Nat.eq_of_beq_eq_true h3
  change (pack n g - pack n f) &&& _ = 0 at h4
  rw [ones_eq, mul_pack] at h4
  exact leAll_aux _ hf hg (by omega) h4

end GapPack
