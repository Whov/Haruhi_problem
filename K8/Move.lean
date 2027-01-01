import K8.Step

/-! The change of the state, and the whole search in `Raw`. -/
namespace K8
set_option exponentiation.threshold 40000
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-- what the check is about -/
structure Rule where
  PR : Nat
  kap : Nat
  G : Nat
  a : Nat → Nat
  d : Nat → Nat
  al : Nat → Nat → Bool
  fl : Nat → Bool

noncomputable def nextS (N : Net) (r : Rule) (s : State) (k e : Nat) : State :=
  ⟨s.used + mk (N.bl (N.sc s.y k)) e, s.u + r.a e - r.d e, s.z + ps r.PR (N.bl (N.sc s.y k)) e - r.kap, N.ls (N.sc s.y k) e⟩

def Allowed (N : Net) (r : Rule) (s : State) (k e : Nat) : Prop :=
  s.used &&& mk (N.bl (N.sc s.y k)) e = 0 ∧ r.kap < s.z + ps r.PR (N.bl (N.sc s.y k)) e ∧
    s.z + ps r.PR (N.bl (N.sc s.y k)) e ≤ r.kap + 8191 ∧ r.al s.u e = true

/-- No walk from this state goes wrong. -/
inductive Good (N : Net) (r : Rule) : State → Prop
  | mk (s : State) (here : r.fl s.u = true → s.z ≤ r.G)
      (next : ∀ k < 5, ∀ e < 7, Allowed N r s k e → Good N r (nextS N r s k e)) : Good N r s

/-! ### The sums of a row -/
theorem PS_zero (tr : T) (PR a : Nat) : PS tr PR a 0 = 0 := rfl
theorem PS_succ (tr : T) (PR a k : Nat) : PS tr PR a (k+1) = PS tr PR a k + wd PR (idt tr a (k%7)) := by
  change PS tr PR a k + ev (Nat.land (Nat.shiftRight (rR tr a) (Nat.mul 13 (Nat.mod k 7))) 8191) (wd PR) = _
  rw [ev_eq]; rfl

theorem wd_eq {PR c : Nat} (h : 116 ≤ c) : wd PR c + pb PR (c-116) * 2^102 = 2^(c-116) * 2^116 := by
  have e : wd PR c = 2^c - 2^102 * pr PR c := by
    change (1 <<< c) - (pr PR c <<< 102) = _
    rw [Nat.one_shiftLeft, Nat.shiftLeft_eq, Nat.mul_comm]
  have p : 2^c = 2^(c-116) * 2^116 := by rw [← Nat.pow_add, Nat.sub_add_cancel h]
  have b := pr_le PR c
  have q : 1 ≤ 2^(c-116) := Nat.one_le_two_pow
  rw [e, pb, Nat.sub_add_cancel h, p]
  generalize 2^(c-116) = X at *
  norm_num at *
  omega

theorem lin1 {X X2 X3 X4 X5 X6 X7 c d : Nat} (ih : X3 + X6*c = X4 + X7*d) (w : X5 + X2*c = X*d) :
    (X3+X5) + (X6+X2)*c = X4 + (X7+X)*d := by
  rw [Nat.add_mul, Nat.add_mul]
  linarith

section
variable {tr ts : T} (ok : Tab tr ts)
include ok

theorem PS_row (PR : Nat) {y e : Nat} (hy : y < 40320) (he : e < 7) :
    PS tr PR (y/7) (y%7+e+1) + ps PR ((netOf tr ts).bl y) e * 2^102 = PS tr PR (y/7) (y%7) + mk ((netOf tr ts).bl y) e * 2^116 := by
  have id : ∀ i, 116 ≤ idt tr (y/7) ((y%7+i)%7) := fun i => ok.id_lo _ (by omega) _ (Nat.mod_lt _ (by decide))
  induction e with
  | zero =>
    rw [PS_succ, Nat.add_assoc]
    have := wd_eq (PR := PR) (id 0)
    exact congrArg _ this
  | succ e ih =>
    have ih := ih (by omega)
    have w := wd_eq (PR := PR) (id (e+1))
    have dis : mk ((netOf tr ts).bl y) e &&& 2^((netOf tr ts).bl y (e+1)) = 0 := by
      apply Nat.eq_of_testBit_eq
      intro q
      rw [Nat.testBit_and, Nat.zero_testBit]
      by_contra no
      simp only [Bool.not_eq_false, Bool.and_eq_true, Nat.testBit_two_pow, decide_eq_true_eq] at no
      obtain ⟨i,hi,e'⟩ := (mk_bit _ _ _).mp no.1
      have e' : idt tr (y/7) ((y%7+i)%7) - 116 = idt tr (y/7) ((y%7+(e+1))%7) - 116 := e'.trans no.2.symm
      have a := id i
      have b := id (e+1)
      have := ok.id_ne (y/7) (by omega) _ (Nat.mod_lt (y%7+i) (by decide)) _ (Nat.mod_lt (y%7+(e+1)) (by decide)) (by
        rw [show idt tr (y/7) ((y%7+i)%7) = idt tr (y/7) ((y%7+(e+1))%7) by omega])
      omega
    have m : mk ((netOf tr ts).bl y) (e+1) = mk ((netOf tr ts).bl y) e + 2^((netOf tr ts).bl y (e+1)) := (add_or _ _ dis).symm
    have A : PS tr PR (y/7) (y%7+(e+1)+1) = PS tr PR (y/7) (y%7+e+1) + wd PR (idt tr (y/7) ((y%7+(e+1))%7)) := PS_succ _ _ _ _
    rw [m, ps, A]
    exact lin1 ih w

theorem PS_big (PR : Nat) {y e : Nat} (hy : y < 40320) : PS tr PR (y/7) (y%7) + 2^102 ≤ PS tr PR (y/7) (y%7+e+1) := by
  induction e with
  | zero =>
    have h := wd_eq (PR := PR) (ok.id_lo (y/7) (by omega) ((y%7+0)%7) (Nat.mod_lt _ (by decide)))
    have b := pr_le PR (idt tr (y/7) ((y%7+0)%7) - 116 + 116)
    have q : 1 ≤ 2^(idt tr (y/7) ((y%7+0)%7) - 116) := Nat.one_le_two_pow
    rw [PS_succ]
    unfold pb at h
    generalize pr PR (idt tr (y/7) ((y%7+0)%7) - 116 + 116) = X at *
    generalize 2^(idt tr (y/7) ((y%7+0)%7) - 116) = X2 at *
    generalize wd PR (idt tr (y/7) ((y%7+0)%7)) = X3 at *
    norm_num at *
    omega
  | succ e ih => exact le_trans ih (by rw [show y%7+(e+1)+1 = (y%7+e+1)+1 by omega, PS_succ tr PR _ (y%7+e+1)]; exact Nat.le_add_right _ _)

theorem DY_eq (PR kap : Nat) (up dn : Nat → Nat) {y e : Nat} (hy : y < 40320) (he : e < 7) (hd : dn e < 2^19) :
    DY tr PR kap up dn (7*y+e) + ps PR ((netOf tr ts).bl y) e * 2^102 + dn e * 2^32 =
      mk ((netOf tr ts).bl y) e * 2^116 + kap * 2^102 + up e * 2^32 + ((netOf tr ts).ls y e + 1) ∧ 2^101 ≤ DY tr PR kap up dn (7*y+e) := by
  have h0 := PS_big ok PR (e := e) hy
  have h := PS_row ok PR hy he
  have b := ps_le PR ((netOf tr ts).bl y) e
  have m := mk_pos ((netOf tr ts).bl y) e
  have f : DY tr PR kap up dn (7*y+e) = DZ tr PR kap (up e) (dn e) (y/7) (y%7) (y%7+e) := by
    unfold DY
    simp only [ev_eq]
    have e1 : Nat.div (7*y+e) 49 = y/7 := by change (7*y+e)/49 = _; omega
    have e2 : Nat.mod (Nat.div (7*y+e) 7) 7 = y%7 := by change (7*y+e)/7%7 = _; omega
    have e3 : Nat.mod (7*y+e) 7 = e := by change (7*y+e)%7 = _; omega
    rw [e1, e2, e3]; rfl
  have g : DZ tr PR kap (up e) (dn e) (y/7) (y%7) (y%7+e) =
      (PS tr PR (y/7) (y%7+e+1) + (kap * 2^102 + (up e * 2^32 + ((netOf tr ts).ls y e + 1)))) - (PS tr PR (y/7) (y%7) + dn e * 2^32) := by
    unfold DZ
    rw [ev_eq, ev_eq]
    have key : ∀ c d : Nat, Nat.sub (Nat.add (PS tr PR (y/7) (Nat.succ (y%7+e))) (Nat.add (Nat.mul kap c) (Nat.add (Nat.mul (up e) d) (Nat.add (Nat.mul 7 (y/7)) (Nat.succ (Nat.mod (y%7+e) 7))))))
        (Nat.add (PS tr PR (y/7) (y%7)) (Nat.mul (dn e) d)) =
        (PS tr PR (y/7) (y%7+e+1) + (kap * c + (up e * d + ((netOf tr ts).ls y e + 1)))) - (PS tr PR (y/7) (y%7) + dn e * d) := fun _ _ => rfl
    exact key _ _
  rw [f, g]
  generalize PS tr PR (y/7) (y%7+e+1) = X3 at *
  generalize PS tr PR (y/7) (y%7) = X4 at *
  generalize ps PR ((netOf tr ts).bl y) e = X6 at *
  generalize mk ((netOf tr ts).bl y) e = X7 at *
  generalize (netOf tr ts).ls y e = X8 at *
  norm_num at *
  omega

omit ok in
theorem ii_eq : ∀ i < 35, ii (2^i) = i := by decide +kernel

omit ok in
theorem DD_split (PR kap : Nat) (up dn : Nat → Nat) {x1 : Nat} (hx : x1 < 65536) (i : Nat) :
    DD tr ts PR kap up dn (Nat.add (2^(16+i)) x1) = D1 tr ts PR kap up dn x1 (2^i) := by
  unfold DD
  rw [ev_eq]
  have p : 2^(16+i) = 65536 * 2^i := by rw [Nat.pow_add]
  have e1 : Nat.shiftRight (Nat.add (2^(16+i)) x1) 16 = 2^i := by
    change (2^(16+i) + x1) >>> 16 = _
    rw [Nat.shiftRight_eq_div_pow, p]; norm_num; omega
  have e2 : Nat.land (Nat.add (2^(16+i)) x1) 65535 = x1 := by
    change (2^(16+i) + x1) &&& (2^16-1) = _
    rw [Nat.and_two_pow_sub_one_eq_mod, p]; norm_num; omega
  rw [e1, e2]

theorem DD_top (PR kap : Nat) (up dn : Nat → Nat) {y : Nat} (hy : y < 40320) :
    DD tr ts PR kap up dn (Nat.add (2^(16+35)) (y+1)) = 65536 - (y+1) := by
  rw [DD_split PR kap up dn (by omega)]
  unfold D1
  have : Nat.beq (2^35) (2^35) = true := Nat.beq_refl _
  have key : ∀ (c A : Nat), c = 2^35 → @Bool.rec (fun _ => Nat) A (Nat.sub 65536 (y+1)) (Nat.beq (2^35) c) = 65536 - (y+1) := by
    rintro _ A rfl; rw [this]; rfl
  rfl

omit ok in
theorem DD_row (PR kap : Nat) (up dn : Nat → Nat) {y k e : Nat} (hy : y < 40320) (hk : k < 5) (he : e < 7) :
    DD tr ts PR kap up dn (Nat.add (2^(16+(7*k+e))) (y+1)) = DY tr PR kap up dn (7 * sct ts y k + e) - (y+1) := by
  rw [DD_split PR kap up dn (by omega)]
  have nb : Nat.beq (2^(7*k+e)) (2^35) = false := by
    have : 2^(7*k+e) < 2^35 := Nat.pow_lt_pow_right (by decide) (by omega)
    cases h : Nat.beq (2^(7*k+e)) (2^35) with
    | false => rfl
    | true => have := Nat.eq_of_beq_eq_true h; omega
  unfold D1
  rw [ii_eq _ (show 7*k+e < 35 by omega), ev_eq, ev_eq]
  have e1 : Nat.div (7*k+e) 7 = k := by change (7*k+e)/7 = _; omega
  have e2 : Nat.mod (7*k+e) 7 = e := by change (7*k+e)%7 = _; omega
  rw [e1, e2]
  have key : ∀ (c A B : Nat), c = 2^35 → @Bool.rec (fun _ => Nat) A B (Nat.beq (2^(7*k+e)) c) = A := by
    rintro _ A B rfl; rw [nb]
  exact key _ _ _ (by norm_num)

theorem next_fits {r : Rule} {s : State} (h : s.Fits) {k e : Nat} (h5 : k < 5) (h6 : e < 7)
    (al : Allowed (netOf tr ts) r s k e) (safe : s.u + r.a e < 2^20) : (nextS (netOf tr ts) r s k e).Fits := by
  have hj := ok.sc_lt s.y h.y k h5
  obtain ⟨free,hb,small,hal⟩ := al
  refine ⟨?_,?_,?_,?_⟩
  · unfold nextS
    dsimp only
    rw [add_or _ _ free]
    refine Nat.or_lt_two_pow h.used (mk_lt (fun j _ => ?_))
    have a := ok.id_hi (sct ts s.y k / 7) (by omega) ((sct ts s.y k % 7 + j) % 7) (Nat.mod_lt _ (by decide))
    have b := ok.id_lo (sct ts s.y k / 7) (by omega) ((sct ts s.y k % 7 + j) % 7) (Nat.mod_lt _ (by decide))
    change idt _ _ _ - 116 < _
    change idt tr (sct ts s.y k / 7) ((sct ts s.y k % 7 + j) % 7) - 116 < 6732
    omega
  · unfold nextS; dsimp only; omega
  · unfold nextS; dsimp only; omega
  · unfold nextS; dsimp only
    change 7*(sct ts s.y k/7) + (sct ts s.y k%7+e)%7 < 40320
    omega

theorem child_top (PR kap : Nat) (up dn : Nat → Nat) {s : State} (h : s.Fits) :
    (s.code + DD tr ts PR kap up dn (Nat.add (2^(16+35)) (s.y+1))) % 65536 = 0 := by
  rw [DD_top ok PR kap up dn h.y]
  have := h.y
  unfold State.code
  norm_num
  omega

theorem child_row {r : Rule} {s : State} (h : s.Fits) {k e : Nat} (h5 : k < 5) (h6 : e < 7)
    (al : Allowed (netOf tr ts) r s k e) (safe : r.d e ≤ s.u + r.a e) (hd : r.d e < 2^19) :
    s.code + DD tr ts r.PR r.kap r.a r.d (Nat.add (2^(16+(7*k+e))) (s.y+1)) = (nextS (netOf tr ts) r s k e).code := by
  rw [DD_row _ _ _ _ h.y h5 h6]
  obtain ⟨q,q'⟩ := DY_eq ok r.PR r.kap r.a r.d (ok.sc_lt s.y h.y k h5) h6 hd
  obtain ⟨hf,big,small,hal⟩ := al
  have z := h.z
  have m := mk_pos ((netOf tr ts).bl (sct ts s.y k)) e
  have p := ps_le r.PR ((netOf tr ts).bl (sct ts s.y k)) e
  have y := h.y
  unfold nextS State.code
  dsimp only
  change _ < s.z + ps r.PR ((netOf tr ts).bl (sct ts s.y k)) e at big
  change s.z + ps r.PR ((netOf tr ts).bl (sct ts s.y k)) e ≤ _ at small
  change s.used * 2^116 + (8191 - s.z) * 2^102 + s.u * 2^32 + (s.y + 1) + _ = (s.used + mk ((netOf tr ts).bl (sct ts s.y k)) e) * 2^116 +
    (8191 - (s.z + ps r.PR ((netOf tr ts).bl (sct ts s.y k)) e - r.kap)) * 2^102 + (s.u + r.a e - r.d e) * 2^32 + ((netOf tr ts).ls (sct ts s.y k) e + 1)
  generalize DY tr r.PR r.kap r.a r.d (7 * sct ts s.y k + e) = X at *
  generalize mk ((netOf tr ts).bl (sct ts s.y k)) e = M at *
  generalize ps r.PR ((netOf tr ts).bl (sct ts s.y k)) e = Q at *
  generalize (netOf tr ts).ls (sct ts s.y k) e = Y at *
  norm_num at *
  omega

/-! ### The pattern -/
section
variable {PR : Nat} (sm : Small (netOf tr ts) PR) {kap G : Nat} (hk : kap ≤ 8000) (hG : G ≤ 8000)
include sm hk hG

theorem pN_eq {s : State} (h : s.Fits) : ∃ f : Nat → Nat, pN tr ts PR kap G s.y s.code = 2^16 * pk 1 36 f ∧ (∀ i < 36, f i ≤ 1) ∧
    (∀ k < 5, ∀ e < 7, s.used &&& mk ((netOf tr ts).bl (sct ts s.y k)) e = 0 → kap < s.z + ps PR ((netOf tr ts).bl (sct ts s.y k)) e → f (7*k+e) = 1) ∧
    (G < s.z → f 35 = 1) := by
  obtain ⟨V,eA,free⟩ := near_eq ok h
  have hA : (8191 - s.z) + 2^14 * V < 2^106 := by
    rw [← eA]; exact lt_trans (Nat.mod_lt _ (by norm_num)) (by norm_num)
  have psl : ∀ i < 36, (if i < 35 then ps PR ((netOf tr ts).bl (sct ts s.y (i/7))) (i%7) else 0) < 2^14 := by
    intro i hi
    split
    · exact ps_small ok sm h.y (by omega) (by omega)
    · decide
  have col : ∀ i, (if i < 35 then co (rw_ tr (sct ts s.y (i/7))) (i%7) else 0) < 2^88 := by
    intro i
    split
    · exact co_lt _ _
    · decide
  have z := h.z
  have sp : ∀ c, ((8191 - s.z) + 2^14 * V) &&& (16383 + 2^14 * c) = (8191 - s.z) + 2^14 * (V &&& c) := by
    intro c
    rw [land_split (by omega) (by norm_num), show (16383:Nat) = 2^14-1 by rfl, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (by omega)]
  have C1 : ∀ i < 36, 2^106 + 8190 - (if i < 35 then kap else G) + (if i < 35 then ps PR ((netOf tr ts).bl (sct ts s.y (i/7))) (i%7) else 0) < 2^107 ∧
      2^106 ≤ 2^106 + 8190 - (if i < 35 then kap else G) + (if i < 35 then ps PR ((netOf tr ts).bl (sct ts s.y (i/7))) (i%7) else 0) := by
    intro i hi
    have := psl i hi
    generalize (if i < 35 then ps PR ((netOf tr ts).bl (sct ts s.y (i/7))) (i%7) else 0) = X at *
    have : (if i < 35 then kap else G) ≤ 8000 := by split <;> assumption
    generalize (if i < 35 then kap else G) = Y at *
    norm_num at *
    omega
  have e := pat_eq (A := (8191 - s.z) + 2^14 * V) hA
    (m := fun i => 16383 + 2^14 * (if i < 35 then co (rw_ tr (sct ts s.y (i/7))) (i%7) else 0))
    (c := fun i => 2^106 + 8190 - (if i < 35 then kap else G) + (if i < 35 then ps PR ((netOf tr ts).bl (sct ts s.y (i/7))) (i%7) else 0))
    (fun i hi => by have := col i; generalize (if i < 35 then co (rw_ tr (sct ts s.y (i/7))) (i%7) else 0) = X at *; norm_num at *; omega)
    (fun i hi => (C1 i hi).1) (fun i hi => le_of_lt (lt_of_lt_of_le hA (C1 i hi).2))
    (xF tr ts s.y) (xC tr ts PR kap G s.y) (xM tr ts PR s.y) s.code eA (xM_eq ok sm h.y) (xC_eq ok sm h.y kap G)
  refine ⟨_, by unfold pN; rw [ev_eq, ev_eq, ev_eq]; exact e, ?_, ?_, ?_⟩
  · intro i hi
    apply Nat.le_of_lt_succ
    apply Nat.div_lt_of_lt_mul
    refine lt_of_le_of_lt (Nat.sub_le _ _) (lt_of_lt_of_eq (C1 i hi).1 (by norm_num))
  · intro k hk' e he fr big
    have := (C1 (7*k+e) (by omega)).1
    rw [if_pos (by omega), if_pos (by omega), show (7*k+e)/7 = k by omega, show (7*k+e)%7 = e by omega] at this
    rw [if_pos (by omega), if_pos (by omega), if_pos (by omega), show (7*k+e)/7 = k by omega, show (7*k+e)%7 = e by omega, sp, free k hk' e he fr]
    generalize ps PR ((netOf tr ts).bl (sct ts s.y k)) e = X at *
    apply Nat.div_eq_of_lt_le <;> · norm_num at *; omega
  · intro big
    rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), sp, Nat.and_zero]
    apply Nat.div_eq_of_lt_le <;> · norm_num; omega

theorem pN_lt {s : State} (h : s.Fits) : pN tr ts PR kap G s.y s.code < 2^52 := by
  obtain ⟨f,e,b,_⟩ := pN_eq ok sm hk hG h
  have := pk_lt (W := 1) (m := 36) (f := f) (fun i hi => by have := b i hi; omega)
  rw [e]
  norm_num at *
  omega

theorem pN_row {s : State} (h : s.Fits) {k e : Nat} (h5 : k < 5) (h6 : e < 7)
    (free : s.used &&& mk ((netOf tr ts).bl (sct ts s.y k)) e = 0) (big : kap < s.z + ps PR ((netOf tr ts).bl (sct ts s.y k)) e) :
    (pN tr ts PR kap G s.y s.code).testBit (16+(7*k+e)) = true := by
  obtain ⟨f,q,b,c,_⟩ := pN_eq ok sm hk hG h
  rw [q, Nat.testBit_two_pow_mul, Nat.add_sub_cancel_left, bit_pk _ b (by omega), c k h5 e h6 free big]
  simp

theorem pN_top {s : State} (h : s.Fits) (big : G < s.z) : (pN tr ts PR kap G s.y s.code).testBit (16+35) = true := by
  obtain ⟨f,q,b,_,c⟩ := pN_eq ok sm hk hG h
  rw [q, Nat.testBit_two_pow_mul, Nat.add_sub_cancel_left, bit_pk _ b (by omega), c big]
  simp
end
end

end K8
