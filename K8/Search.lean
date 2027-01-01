import K8.Lanes
import K8.Raw

/-! What the numbers in `Raw` say: rows, prices and the test of all next rows. -/
namespace K8
set_option exponentiation.threshold 40000
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

theorem ev_eq {α : Type} (n : Nat) (f : Nat → α) : ev n f = f n := by cases n <;> rfl

/-- bit of the block at place `i` of row `a` -/
noncomputable def idt (tr : T) (a i : Nat) : Nat := Nat.land (Nat.shiftRight (rR tr a) (Nat.mul 13 i)) 8191
/-- next word -/
noncomputable def sct (ts : T) (x j : Nat) : Nat := Nat.land (Nat.shiftRight (rS ts x) (Nat.mul 16 j)) 65535

structure Tab (tr ts : T) : Prop where
  id_lo : ∀ a < 5760, ∀ i < 7, 116 ≤ idt tr a i
  id_hi : ∀ a < 5760, ∀ i < 7, idt tr a i < 6848
  id_col : ∀ a < 5760, ∀ i < 7, 14 ≤ idt tr a i % 102
  id_ne : ∀ a < 5760, ∀ i < 7, ∀ i' < 7, idt tr a i % 102 = idt tr a i' % 102 → i = i'
  sc_lt : ∀ x < 40320, ∀ j < 5, sct ts x j < 40320
  near : ∀ x < 40320, ∀ j < 5, ∀ j' < 5, ∀ i < 7, ∀ i' < 7,
    idt tr (sct ts x j / 7) i % 102 = idt tr (sct ts x j' / 7) i' % 102 → idt tr (sct ts x j / 7) i = idt tr (sct ts x j' / 7) i'

/-- index functions: blocks and last words of the rows from a word, and the five next words -/
structure Net where
  bl : Nat → Nat → Nat
  ls : Nat → Nat → Nat
  sc : Nat → Nat → Nat

noncomputable def netOf (tr ts : T) : Net where
  bl x i := idt tr (x/7) ((x%7+i)%7) - 116
  ls x i := 7*(x/7) + (x%7+i)%7
  sc x j := sct ts x j

/-- blocks `0..e` as a set of bits -/
def mk (bl : Nat → Nat) : Nat → Nat
  | 0 => 2^(bl 0)
  | e+1 => mk bl e ||| 2^(bl (e+1))

theorem mk_lt {B : Nat} {bl : Nat → Nat} {e : Nat} (h : ∀ i ≤ e, bl i < B) : mk bl e < 2^B := by
  induction e with
  | zero => exact Nat.pow_lt_pow_right (by decide) (h 0 (le_refl _))
  | succ e ih => exact Nat.or_lt_two_pow (ih (fun i hi => h i (by omega))) (Nat.pow_lt_pow_right (by decide) (h _ (le_refl _)))

theorem mk_pos (bl : Nat → Nat) (e : Nat) : 1 ≤ mk bl e := by
  induction e with
  | zero => exact Nat.one_le_two_pow
  | succ e ih => exact le_trans ih Nat.left_le_or

theorem mk_bit (bl : Nat → Nat) (e j : Nat) : (mk bl e).testBit j = true ↔ ∃ i ≤ e, bl i = j := by
  induction e with
  | zero => simp [mk, Nat.testBit_two_pow]
  | succ e ih =>
    rw [mk, Nat.testBit_or, Bool.or_eq_true, ih, Nat.testBit_two_pow]
    simp only [decide_eq_true_eq]
    constructor
    · rintro (⟨i,h,e'⟩|h)
      · exact ⟨i,by omega,e'⟩
      · exact ⟨_,le_refl _,h⟩
    · rintro ⟨i,h,e'⟩
      by_cases q : i = e+1
      · subst q; exact Or.inr e'
      · exact Or.inl ⟨i,by omega,e'⟩

/-- price of block `c` -/
noncomputable def pb (PR c : Nat) : Nat := pr PR (c+116)

/-- sum of prices of the blocks `0..e` -/
noncomputable def ps (PR : Nat) (bl : Nat → Nat) : Nat → Nat
  | 0 => pb PR (bl 0)
  | e+1 => ps PR bl e + pb PR (bl (e+1))

theorem pr_le (PR c : Nat) : pr PR c ≤ 4095 := by
  change Nat.land _ 4095 ≤ 4095
  exact Nat.and_le_right

theorem ps_le (PR : Nat) (bl : Nat → Nat) (e : Nat) : ps PR bl e ≤ 4095 * (e+1) := by
  induction e with
  | zero => simpa [ps, pb] using pr_le PR (bl 0 + 116)
  | succ e ih => have := pr_le PR (bl (e+1) + 116); rw [ps]; unfold pb; omega

theorem ps_mono (PR : Nat) (bl : Nat → Nat) {e e' : Nat} (h : e ≤ e') : ps PR bl e ≤ ps PR bl e' := by
  induction h with
  | refl => exact le_refl _
  | step _ ih => exact le_trans ih (Nat.le_add_right _ _)

theorem idt_le (tr : T) (a i : Nat) : idt tr a i ≤ 8191 := Nat.and_le_right
theorem tw_eq (c : Nat) : tw c = 2^c := by change 1 <<< c = _; rw [Nat.one_shiftLeft]
theorem shl (a b : Nat) : Nat.shiftLeft a b = 2^b * a := by change a <<< b = _; rw [Nat.shiftLeft_eq, Nat.mul_comm]

/-! ### The blocks near a word -/
theorem FM_eq (tr : T) (a : Nat) : FM tr a = mk (idt tr a) 6 := by
  unfold FM FM0
  simp only [ev_eq, tw_eq]
  have l : ∀ a b, Nat.lor a b = a ||| b := fun _ _ => rfl
  simp only [mk, l]
  simp only [Nat.or_assoc]
  rfl

theorem FM_bit (tr : T) (a p : Nat) : (FM tr a).testBit p = true ↔ ∃ i < 7, idt tr a i = p := by
  rw [FM_eq, mk_bit]
  constructor
  · rintro ⟨i,h,e⟩; exact ⟨i,by omega,e⟩
  · rintro ⟨i,h,e⟩; exact ⟨i,by omega,e⟩

theorem xF_eq (tr ts : T) (x : Nat) : xF tr ts x = (2^102 * (2^14-1)) ||| (FM tr (sct ts x 0 / 7) ||| (FM tr (sct ts x 1 / 7) |||
    (FM tr (sct ts x 2 / 7) ||| (FM tr (sct ts x 3 / 7) ||| FM tr (sct ts x 4 / 7))))) := by
  unfold xF xF0
  simp only [ev_eq, FF]
  rfl

theorem xF_bit (tr ts : T) (x p : Nat) : (xF tr ts x).testBit p = true ↔
    (102 ≤ p ∧ p < 116) ∨ ∃ j < 5, ∃ i < 7, idt tr (sct ts x j / 7) i = p := by
  rw [xF_eq]
  simp only [Nat.testBit_or, Bool.or_eq_true, FM_bit, Nat.testBit_two_pow_mul, Nat.testBit_two_pow_sub_one, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro (h|h|h|h|h|h)
    · exact Or.inl ⟨h.1, by omega⟩
    · exact Or.inr ⟨0,by decide,h⟩
    · exact Or.inr ⟨1,by decide,h⟩
    · exact Or.inr ⟨2,by decide,h⟩
    · exact Or.inr ⟨3,by decide,h⟩
    · exact Or.inr ⟨4,by decide,h⟩
  · rintro (h|⟨j,hj,h⟩)
    · exact Or.inl ⟨h.1, by omega⟩
    · interval_cases j
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))

/-! ### Rows in lanes -/
/-- sum over the first blocks of a row, going round -/
def cs (g : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k+1 => cs g k + g (k%7)

/-- colours and prices of the blocks `0..e` -/
noncomputable def ln (PR : Nat) (g : Nat → Nat) : Nat → Nat
  | 0 => cg PR (g 0)
  | e+1 => ln PR g e + cg PR (g (e+1))

theorem cs_ln (PR : Nat) (g : Nat → Nat) (s e : Nat) :
    cs (fun i => cg PR (g i)) (s+1+e) = cs (fun i => cg PR (g i)) s + ln PR (fun i => g ((s+i)%7)) e := by
  induction e with
  | zero => rfl
  | succ e ih =>
    rw [← Nat.add_assoc, cs, ih, ln, Nat.add_assoc, show s+1+e = s+(e+1) by omega]

theorem cg_eq (PR c : Nat) : cg PR c = 2^(c%102) + pr PR c := by
  change (1 <<< (c%102)) + pr PR c = _
  rw [Nat.one_shiftLeft]

theorem cg_lt (PR c : Nat) : cg PR c < 2^102 := by
  rw [cg_eq]
  have a : 2^(c%102) ≤ 2^101 := Nat.pow_le_pow_right (by decide) (by omega)
  have b := pr_le PR c
  norm_num at a ⊢
  omega

theorem cs_lt {g : Nat → Nat} (h : ∀ i, g i < 2^102) {k : Nat} (hk : k ≤ 15) : cs g k < 2^107 := by
  have : ∀ k, cs g k ≤ k * 2^102 := by
    intro k
    induction k with
    | zero => simp [cs]
    | succ k ih => have := h (k%7); rw [cs, Nat.succ_mul]; omega
  have a := this k
  have : k * 2^102 ≤ 15 * 2^102 := Nat.mul_le_mul_right _ hk
  norm_num at *
  omega

/-- how often block `e` occurs before lane `k` -/
def dw (e k : Nat) : Nat := (if e < k then 1 else 0) + (if e + 7 < k then 1 else 0)

theorem Q_eq (tr : T) (PR a : Nat) : Q tr PR a = pk 107 15 (cs (fun i => cg PR (idt tr a i))) := by
  have e : Q tr PR a = Q0 PR (rR tr a) := rfl
  rw [e]
  unfold Q0
  simp only [ev_eq]
  have h : ∀ i < 7, Nat.land (Nat.shiftRight (rR tr a) (Nat.mul 13 i)) 8191 = idt tr a i := fun _ _ => rfl
  have h0 := h 0 (by decide); have h1 := h 1 (by decide); have h2 := h 2 (by decide); have h3 := h 3 (by decide)
  have h4 := h 4 (by decide); have h5 := h 5 (by decide); have h6 := h 6 (by decide)
  simp only [Nat.mul_eq, Nat.mul_zero, Nat.mul_one, Nat.reduceMul] at h0 h1 h2 h3 h4 h5 h6
  rw [h0, h1, h2, h3, h4, h5, h6]
  generalize cg PR = f
  generalize idt tr a = g
  have key : ∀ L0 L1 L2 L3 L4 L5 L6 : Nat, L0 = pk 107 15 (dw 0) → L1 = pk 107 15 (dw 1) → L2 = pk 107 15 (dw 2) →
      L3 = pk 107 15 (dw 3) → L4 = pk 107 15 (dw 4) → L5 = pk 107 15 (dw 5) → L6 = pk 107 15 (dw 6) →
      Nat.add (Nat.mul (f (g 0)) L0) (Nat.add (Nat.mul (f (g 1)) L1) (Nat.add (Nat.mul (f (g 2)) L2) (Nat.add (Nat.mul (f (g 3)) L3)
        (Nat.add (Nat.mul (f (g 4)) L4) (Nat.add (Nat.mul (f (g 5)) L5) (Nat.mul (f (g 6)) L6)))))) = pk 107 15 (cs fun i => f (g i)) := by
    rintro _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl rfl
    have s : ∀ a b, Nat.add a b = a + b := fun _ _ => rfl
    have m : ∀ a b, Nat.mul a b = a * b := fun _ _ => rfl
    simp only [s, m, ← pk_mul, ← pk_add]
    apply pk_congr
    intro k hk
    interval_cases k <;> simp [cs, dw] <;> ring
  exact key _ _ _ _ _ _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

/-- blocks of the row from place `s` -/
noncomputable def rw_ (tr : T) (y i : Nat) : Nat := idt tr (y/7) ((y%7+i)%7)

theorem LQ_eq (tr : T) (PR y : Nat) : LQ tr PR y = pk 107 7 (ln PR (rw_ tr y)) := by
  unfold LQ L0
  rw [ev_eq, Q_eq]
  set f := cs (fun i => cg PR (idt tr (Nat.div y 7) i)) with hf
  have lt : ∀ i < 15, f i < 2^107 := fun i hi => cs_lt (fun _ => cg_lt PR _) (by omega)
  have hs : y % 7 < 7 := Nat.mod_lt _ (by decide)
  set s := y % 7 with hs'
  have c1 : ∀ c d : Nat, c = 2^(107*7)-1 → d = 2^107-1 → ∀ o : Nat, o = pk 107 7 (fun _ => 1) → 
      Nat.sub (Nat.land (Nat.shiftRight (pk 107 15 f) (Nat.mul 107 (Nat.succ (Nat.mod y 7)))) c)
        (Nat.mul (Nat.land (Nat.shiftRight (pk 107 15 f) (Nat.mul 107 (Nat.mod y 7))) d) o) = pk 107 7 (ln PR (rw_ tr y)) := by
    rintro c d rfl rfl o rfl
    have e1 := pk_shift (W := 107) (k := s+1) (m := 7) (n := 7-s) (f := f) (fun i hi => lt i (by omega))
    have e2 := pk_shift (W := 107) (k := s) (m := 1) (n := 14-s) (f := f) (fun i hi => lt i (by omega))
    rw [show s+1+7+(7-s) = 15 by omega] at e1
    rw [show s+1+(14-s) = 15 by omega] at e2
    have e3 : pk 107 1 (fun i => f (s+i)) = f s := by simp [pk]
    rw [e3, Nat.mul_one] at e2
    change ((pk 107 15 f >>> (107*(s+1))) &&& (2^(107*7)-1)) - ((pk 107 15 f >>> (107*s)) &&& (2^107-1)) * pk 107 7 (fun _ => 1) = _
    rw [e1, e2, pk_one, ← pk_sub]
    · apply pk_congr
      intro i hi
      rw [hf, cs_ln]
      exact Nat.add_sub_cancel_left ..
    · intro i hi
      rw [hf, cs_ln]
      exact Nat.le_add_right _ _
  exact c1 _ _ (by norm_num) (by norm_num) _ (by decide +kernel)

/-- colours of the blocks `0..e` -/
def co (g : Nat → Nat) : Nat → Nat := mk (fun i => g i % 102 - 14)

theorem ln_eq {PR : Nat} {g : Nat → Nat} (h1 : ∀ i < 7, 14 ≤ g i % 102) (h2 : ∀ i < 7, ∀ i' < 7, g i % 102 = g i' % 102 → i = i')
    {e : Nat} (he : e < 7) (h0 : ∀ i < 7, 116 ≤ g i) :
    ln PR g e = ps PR (fun i => g i - 116) e + 2^14 * co g e := by
  have one : ∀ i < 7, cg PR (g i) = pb PR (g i - 116) + 2^14 * 2^(g i % 102 - 14) := by
    intro i hi
    have := h1 i hi
    rw [cg_eq, ← Nat.pow_add, Nat.add_sub_cancel' this, pb, Nat.sub_add_cancel (h0 i hi), Nat.add_comm]
  induction e with
  | zero => exact one 0 (by decide)
  | succ e ih =>
    have dis : co g e &&& 2^(g (e+1) % 102 - 14) = 0 := by
      apply Nat.eq_of_testBit_eq
      intro q
      rw [Nat.testBit_and, Nat.zero_testBit]
      by_contra no
      simp only [Bool.not_eq_false, Bool.and_eq_true, Nat.testBit_two_pow, decide_eq_true_eq] at no
      obtain ⟨i,hi,e'⟩ := (mk_bit _ _ _).mp no.1
      have a := h1 i (by omega)
      have b := h1 (e+1) he
      have := h2 i (by omega) (e+1) he (by have := no.2; omega)
      omega
    rw [ln, ih (by omega), one _ he, ps]
    have : co g (e+1) = co g e + 2^(g (e+1) % 102 - 14) := (add_or _ _ dis).symm
    rw [this]
    ring

theorem co_lt (g : Nat → Nat) (e : Nat) : co g e < 2^88 := mk_lt fun i _ => by
  have := Nat.mod_lt (g i) (show 0 < 102 by decide)
  omega

end K8
