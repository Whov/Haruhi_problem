import K8.Move

/-! The whole search in `Raw`. -/
namespace K8
set_option exponentiation.threshold 40000
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
attribute [local irreducible] pk pat xC xM xF

section srch
variable (P : Nat → Nat → Nat) (X : Nat → Nat)

/-- the state's last word must not be 0 -/
def pick (f : Nat → Bool) (c : Nat) : Bool := @Nat.rec (fun _ => Bool) false (fun y _ => f y) c
omit P X in
theorem pick_true {f : Nat → Bool} {c : Nat} (h : pick f c = true) : ∃ y, c = y+1 ∧ f y = true := by
  cases c with
  | zero => exact absurd h (by simp [pick])
  | succ y => exact ⟨y,rfl,h⟩
def some' (f : Nat → Bool) (c : Nat) : Bool := @Nat.rec (fun _ => Bool) true (fun m _ => f (Nat.succ m)) c
omit P X in
theorem some'_true {f : Nat → Bool} {c : Nat} (h : some' f c = true) : c = 0 ∨ f c = true := by
  cases c with
  | zero => exact Or.inl rfl
  | succ y => exact Or.inr h

theorem low16 (X : Nat) : Nat.land X 65535 = X % 65536 := by
  change X &&& (2^16-1) = _
  rw [Nat.and_two_pow_sub_one_eq_mod]

theorem go_eq (r : Nat → Nat → Nat → Bool) (S : Nat) : go P r S = pick (fun y => some' (r (y+1) S) (P y S)) (S % 65536) := by
  rw [← low16]; rfl

theorem srch_zero (x S c : Nat) : srch P X 0 x S c = false := rfl
theorem srch_succ (n x S c : Nat) (h : srch P X (n+1) x S c = true) :
    go P (srch P X n) (S + X (Nat.add (Nat.gcd c (2^52)) x)) = true ∧ some' (srch P X n x S) (c - Nat.gcd c (2^52)) = true := by
  have key : ∀ g a : Nat, g = 2^52 → @Bool.rec (fun _ => Bool) false (@Nat.rec (fun _ => Bool) true (fun m _ => srch P X n x S (Nat.succ m)) (Nat.sub c (Nat.gcd c g)))
      (go P (srch P X n) (Nat.add S (ev (Nat.add (Nat.gcd c g) x) X))) = true → 
      go P (srch P X n) (S + X (Nat.add (Nat.gcd c (2^52)) x)) = true ∧ some' (srch P X n x S) (c - Nat.gcd c (2^52)) = true := by
    rintro g _ rfl h
    rw [ev_eq] at h
    change (@Bool.rec (fun _ => Bool) false (some' (srch P X n x S) (c - Nat.gcd c (2^52))) (go P (srch P X n) (S + X (Nat.add (Nat.gcd c (2^52)) x)))) = true at h
    cases q : go P (srch P X n) (S + X (Nat.add (Nat.gcd c (2^52)) x)) with
    | false => rw [q] at h; exact absurd h Bool.false_ne_true
    | true => rw [q] at h; exact ⟨rfl,h⟩
  exact key 4503599627370496 0 (by norm_num) h
end srch

/-- everything that is needed of the numbers -/
structure Abs (N : Net) (r : Rule) (P : Nat → Nat → Nat) (X : Nat → Nat) : Prop where
  le : ∀ s : State, s.Fits → P s.y s.code < 2^52
  row : ∀ s : State, s.Fits → ∀ k e, k < 5 → e < 7 → Allowed N r s k e → (P s.y s.code).testBit (16+(7*k+e)) = true
  top : ∀ s : State, s.Fits → r.fl s.u = true → r.G < s.z → (P s.y s.code).testBit (16+35) = true
  ctop : ∀ s : State, s.Fits → (s.code + X (Nat.add (2^(16+35)) (s.y+1))) % 65536 = 0
  crow : ∀ s : State, s.Fits → ∀ k e, k < 5 → e < 7 → Allowed N r s k e →
    s.code + X (Nat.add (2^(16+(7*k+e))) (s.y+1)) = (nextS N r s k e).code
  nfits : ∀ s : State, s.Fits → ∀ k e, k < 5 → e < 7 → Allowed N r s k e → (nextS N r s k e).Fits

theorem State.code_y {s : State} (h : s.Fits) : s.code % 65536 = s.y + 1 := by
  have := h.y
  unfold State.code
  norm_num
  omega

section main
variable {N : Net} {r : Rule} {P : Nat → Nat → Nat} {X : Nat → Nat} (su : Abs N r P X)
include su

theorem go_good {n : Nat}
    (ih : ∀ s : State, s.Fits → ∀ c, c ≠ 0 → c < 2^52 → srch P X n (s.y+1) s.code c = true →
      ∀ i < 36, c.testBit (16+i) = true → i < 35 ∧ (Allowed N r s (i/7) (i%7) → Good N r (nextS N r s (i/7) (i%7))))
    {s : State} (h : s.Fits) (yes : go P (srch P X n) s.code = true) : Good N r s := by
  have top := su.top s h
  have row := su.row s h
  have le := su.le s h
  rw [go_eq, State.code_y h] at yes
  obtain ⟨y,e,yes⟩ := pick_true yes
  have e : y = s.y := by omega
  subst e
  rcases some'_true yes with q|q
  · rw [q] at row top
    refine Good.mk s ?_ ?_
    · intro f
      by_contra b
      have := top f (by omega)
      simp at this
    · intro k h5 e' h6 al
      have := row k e' h5 h6 al
      simp at this
  · by_cases z : P s.y s.code = 0
    · rw [z] at row top
      refine Good.mk s ?_ ?_
      · intro f
        by_contra b
        have := top f (by omega)
        simp at this
      · intro k h5 e' h6 al
        have := row k e' h5 h6 al
        simp at this
    have all := ih s h _ z le q
    refine Good.mk s ?_ ?_
    · intro f
      by_contra b
      have := (all 35 (by decide) (top f (by omega))).1
      omega
    · intro k h5 e' h6 al
      have := (all (7*k+e') (by omega) (row k e' h5 h6 al)).2
      rw [show (7*k+e')/7 = k by omega, show (7*k+e')%7 = e' by omega] at this
      exact this al

theorem srch_good (n : Nat) : ∀ s : State, s.Fits → ∀ c, c ≠ 0 → c < 2^52 → srch P X n (s.y+1) s.code c = true →
      ∀ i < 36, c.testBit (16+i) = true → i < 35 ∧ (Allowed N r s (i/7) (i%7) → Good N r (nextS N r s (i/7) (i%7))) := by
  induction n with
  | zero => intro s _ c _ _ h; rw [srch_zero] at h; contradiction
  | succ n ih =>
    intro s h c h0 hc yes i hi bit
    obtain ⟨g1,g2⟩ := srch_succ P X n _ _ _ yes
    obtain ⟨e,he,g,b,rest⟩ := low_bit h0 hc
    rw [g] at g1 g2
    by_cases same : 16+i = e
    · subst same
      have he' : i < 35 := by
        by_contra no
        have : i = 35 := by omega
        subst this
        rw [go_eq, su.ctop s h] at g1
        exact absurd g1 (by simp [pick])
      refine ⟨he',?_⟩
      intro al
      have c1 := su.crow s h (i/7) (i%7) (by omega) (by omega) al
      rw [Nat.div_add_mod] at c1
      have f := su.nfits s h (i/7) (i%7) (by omega) (by omega) al
      rw [c1] at g1
      exact go_good su ih f g1
    · have b2 := rest (16+i)
      rw [bit] at b2
      simp only [Bool.true_and, decide_eq_true_eq.mpr same] at b2
      have nz : c - 2^e ≠ 0 := by intro w; rw [w] at b2; simp at b2
      exact ih s h _ nz (by omega) ((some'_true g2).resolve_left nz) i hi b2

theorem node_good {n : Nat} {s : State} (h : s.Fits) (yes : node P X n s.code = true) : Good N r s :=
  go_good su (srch_good su n) h yes

end main

/-- The filter keeps every row that the rule allows. -/
structure FiltOK (r : Rule) (flt : Nat → Nat → Nat) : Prop where
  row : ∀ s : State, s.Fits → ∀ p k e, k < 5 → e < 7 → p.testBit (16+(7*k+e)) = true → r.al s.u e = true → (flt p s.code).testBit (16+(7*k+e)) = true
  top : ∀ s : State, s.Fits → ∀ p, p.testBit (16+35) = true → r.fl s.u = true → (flt p s.code).testBit (16+35) = true
  le : ∀ p S, p < 2^52 → flt p S < 2^52

structure Setup (tr ts : T) (r : Rule) (flt : Nat → Nat → Nat) : Prop where
  ok : Tab tr ts
  sm : Small (netOf tr ts) r.PR
  kap : r.kap ≤ 8000
  G : r.G ≤ 8000
  hd : ∀ e < 7, r.d e < 2^19
  filt : FiltOK r flt
  safe : ∀ u e, e < 7 → r.al u e = true → r.d e ≤ u + r.a e ∧ u + r.a e < 2^20

theorem Setup.abs {tr ts : T} {r : Rule} {flt : Nat → Nat → Nat} (su : Setup tr ts r flt) :
    Abs (netOf tr ts) r (fun y S => flt (pN tr ts r.PR r.kap r.G y S) S) (DD tr ts r.PR r.kap r.a r.d) where
  le s h := su.filt.le _ s.code (pN_lt su.ok su.sm su.kap su.G h)
  row s h k e h5 h6 al := su.filt.row s h _ k e h5 h6 (pN_row su.ok su.sm su.kap su.G h h5 h6 al.1 al.2.1) al.2.2.2
  top s h f b := su.filt.top s h _ (pN_top su.ok su.sm su.kap su.G h b) f
  ctop s h := child_top su.ok _ _ _ _ h
  crow s h k e h5 h6 al := child_row su.ok h h5 h6 al (su.safe _ _ h6 al.2.2.2).1 (su.hd _ h6)
  nfits s h k e h5 h6 al := next_fits su.ok h h5 h6 al (su.safe _ _ h6 al.2.2.2).2
end K8
