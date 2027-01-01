import K8.Search

/-! The test of all next rows at once. -/
namespace K8
set_option exponentiation.threshold 40000
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

theorem five_eq (r : Nat) (c : Nat → Nat) (hc : ∀ j < 5, c j = Nat.land (Nat.shiftRight r (Nat.mul 16 j)) 65535) (f : Nat → Nat) (g : Nat → Nat → Nat)
    (h : ∀ j < 5, f (c j) = pk 107 7 (g j)) :
    Nat.add (Nat.shiftLeft (f (Nat.land (Nat.shiftRight r 0) 65535)) 0) (Nat.add (Nat.shiftLeft (f (Nat.land (Nat.shiftRight r 16) 65535)) 749)
      (Nat.add (Nat.shiftLeft (f (Nat.land (Nat.shiftRight r 32) 65535)) 1498) (Nat.add (Nat.shiftLeft (f (Nat.land (Nat.shiftRight r 48) 65535)) 2247)
      (Nat.shiftLeft (f (Nat.land (Nat.shiftRight r 64) 65535)) 2996)))) = pk 107 35 (fun i => g (i/7) (i%7)) := by
  have b0 := hc 0 (by decide)
  have b1 := hc 1 (by decide)
  have b2 := hc 2 (by decide)
  have b3 := hc 3 (by decide)
  have b4 := hc 4 (by decide)
  simp only [Nat.mul_eq, Nat.mul_zero, Nat.mul_one, Nat.reduceMul] at b0 b1 b2 b3 b4
  rw [← b0, ← b1, ← b2, ← b3, ← b4, h 0 (by decide), h 1 (by decide), h 2 (by decide), h 3 (by decide), h 4 (by decide)]
  have s : ∀ a b, Nat.add a b = a + b := fun _ _ => rfl
  simp only [shl, s]
  have piece : ∀ j, pk 107 7 (fun i => g ((7*j+i)/7) ((7*j+i)%7)) = pk 107 7 (g j) := by
    intro j
    apply pk_congr
    intro i hi
    rw [show (7*j+i)/7 = j by omega, show (7*j+i)%7 = i by omega]
  rw [show (35:Nat) = 7 + (7 + (7 + (7 + 7))) by rfl, pk_cat, pk_cat, pk_cat, pk_cat]
  have p0 := piece 0
  have p1 := piece 1
  have p2 := piece 2
  have p3 := piece 3
  have p4 := piece 4
  simp only [← Nat.add_assoc, Nat.mul_zero, Nat.zero_add, Nat.mul_one, Nat.reduceMul, Nat.reduceAdd] at p0 p1 p2 p3 p4 ⊢
  rw [p0, p1, p2, p3, p4]
  simp only [Nat.mul_add, ← Nat.mul_assoc, ← Nat.pow_add, Nat.reduceMul, Nat.reduceAdd, Nat.pow_zero, Nat.one_mul, Nat.add_assoc]

theorem xL_eq (tr ts : T) (PR x : Nat) : xL tr ts PR x = pk 107 35 (fun i => ln PR (rw_ tr (sct ts x (i/7))) (i%7)) := by
  unfold xL xL0
  simp only [ev_eq]
  exact five_eq (rS ts x) (sct ts x) (fun _ _ => rfl) (LQ tr PR) (fun j => ln PR (rw_ tr (sct ts x j))) (fun j _ => LQ_eq tr PR _)

/-- A state of the search. -/
structure State where
  used : Nat
  u : Nat
  z : Nat
  y : Nat

def State.code (s : State) : Nat := s.used * 2^116 + (8191 - s.z) * 2^102 + s.u * 2^32 + (s.y + 1)

structure State.Fits (s : State) : Prop where
  used : s.used < 2^6732
  u : s.u < 2^20
  z : s.z ≤ 8191
  y : s.y < 40320

theorem code_split {s : State} (h : s.Fits) : ∃ l < 2^102, s.code = l + 2^102 * ((8191 - s.z) + 2^14 * s.used) := by
  have := h.u; have := h.y
  refine ⟨s.u * 2^32 + (s.y + 1), ?_, ?_⟩
  · norm_num at *; omega
  · unfold State.code
    norm_num
    try omega

theorem code_bit {s : State} (h : s.Fits) {p : Nat} (hp : 102 ≤ p) :
    s.code.testBit p = if p < 116 then (8191 - s.z).testBit (p-102) else s.used.testBit (p-116) := by
  obtain ⟨l,hl,e⟩ := code_split h
  rw [e, Nat.add_comm, Nat.testBit_two_pow_mul_add _ hl, if_neg (by omega), Nat.add_comm, Nat.testBit_two_pow_mul_add _ (by omega)]
  by_cases q : p < 116
  · rw [if_pos q, if_pos (by omega)]
  · rw [if_neg q, if_neg (by omega)]; congr 1

section
variable {tr ts : T} (ok : Tab tr ts)
include ok

theorem near_lo {x : Nat} (hx : x < 40320) {j i : Nat} (hj : j < 5) (hi : i < 7) :
    116 ≤ idt tr (sct ts x j / 7) i ∧ 14 ≤ idt tr (sct ts x j / 7) i % 102 := by
  have := ok.sc_lt x hx j hj
  exact ⟨ok.id_lo _ (by omega) i hi, ok.id_col _ (by omega) i hi⟩

/-- the used blocks near the word, by colours -/
theorem near_eq {s : State} (h : s.Fits) : ∃ V, (s.code &&& xF tr ts s.y) % (2^102-1) = (8191 - s.z) + 2^14 * V ∧
    ∀ j < 5, ∀ e < 7, s.used &&& mk ((netOf tr ts).bl (sct ts s.y j)) e = 0 → V &&& co (rw_ tr (sct ts s.y j)) e = 0 := by
  have bits : ∀ p, (s.code &&& xF tr ts s.y).testBit p = true ↔ (102 ≤ p ∧ p < 116 ∧ (8191 - s.z).testBit (p-102) = true) ∨
      ((∃ j < 5, ∃ i < 7, idt tr (sct ts s.y j / 7) i = p) ∧ s.used.testBit (p-116) = true) := by
    intro p
    rw [Nat.testBit_and, Bool.and_eq_true, xF_bit]
    constructor
    · rintro ⟨a,b|⟨j,hj,i,hi,e⟩⟩
      · rw [code_bit h b.1, if_pos b.2] at a
        exact Or.inl ⟨b.1,b.2,a⟩
      · have := near_lo ok h.y hj hi
        rw [code_bit h (by omega), if_neg (by omega)] at a
        exact Or.inr ⟨⟨j,hj,i,hi,e⟩,a⟩
    · rintro (⟨a,b,c⟩|⟨⟨j,hj,i,hi,e⟩,a⟩)
      · rw [code_bit h a, if_pos b]; exact ⟨c,Or.inl ⟨a,b⟩⟩
      · have := near_lo ok h.y hj hi
        rw [code_bit h (by omega), if_neg (by omega)]
        exact ⟨a,Or.inr ⟨j,hj,i,hi,e⟩⟩
  have F := fold (D := 102) (q0 := 13) (by decide) (s.code &&& xF tr ts s.y)
    (by
      intro p p' a b e
      rcases (bits p).mp a with ⟨a1,a2,_⟩|⟨⟨j,hj,i,hi,a1⟩,_⟩ <;> rcases (bits p').mp b with ⟨b1,b2,_⟩|⟨⟨j',hj',i',hi',b1⟩,_⟩
      · omega
      · have := near_lo ok h.y hj' hi'; omega
      · have := near_lo ok h.y hj hi; omega
      · rw [← a1, ← b1]
        exact ok.near _ h.y j hj j' hj' i hi i' hi' (by rw [a1, b1, e]))
    (by
      intro p a e
      rcases (bits p).mp a with ⟨a1,a2,a3⟩|⟨⟨j,hj,i,hi,a1⟩,_⟩
      · have : p = 115 := by omega
        subst this
        rw [Nat.testBit_lt_two_pow (by norm_num; omega)] at a3
        contradiction
      · have := near_lo ok h.y hj hi; omega)
  set A := (s.code &&& xF tr ts s.y) % (2^102-1) with hA
  have low : A % 2^14 = 8191 - s.z := by
    apply Nat.eq_of_testBit_eq
    intro q
    rw [Nat.testBit_mod_two_pow, Bool.eq_iff_iff, Bool.and_eq_true, decide_eq_true_eq, F]
    constructor
    · rintro ⟨hq,p,a,e⟩
      rcases (bits p).mp a with ⟨a1,a2,a3⟩|⟨⟨j,hj,i,hi,a1⟩,_⟩
      · rwa [show p - 102 = q by omega] at a3
      · have := near_lo ok h.y hj hi; omega
    · intro a
      have hq : q < 14 := by
        by_contra no
        rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 8191 - s.z < 2^14 by omega) (Nat.pow_le_pow_right (by decide) (by omega)))] at a
        contradiction
      exact ⟨hq,q+102,(bits _).mpr (Or.inl ⟨by omega,by omega,by rwa [Nat.add_sub_cancel]⟩),by omega⟩
  refine ⟨A / 2^14, by rw [← low, Nat.mod_add_div], ?_⟩
  intro j hj e he free
  apply Nat.eq_of_testBit_eq
  intro q
  rw [Nat.testBit_and, Nat.zero_testBit]
  by_contra no
  simp only [Bool.not_eq_false, Bool.and_eq_true] at no
  obtain ⟨a,b⟩ := no
  rw [Nat.testBit_div_two_pow] at a
  obtain ⟨p,a,r⟩ := (F _).mp a
  obtain ⟨i,hi,b⟩ := (mk_bit _ _ _).mp b
  have n0 := near_lo ok h.y hj (i := (sct ts s.y j % 7 + i) % 7) (Nat.mod_lt _ (by decide))
  unfold rw_ at b
  rcases (bits p).mp a with ⟨a1,a2,a3⟩|⟨⟨j',hj',i',hi',a1⟩,a2⟩
  · omega
  · have eq := ok.near _ h.y j hj j' hj' ((sct ts s.y j % 7 + i) % 7) (Nat.mod_lt _ (by decide)) i' hi' (by rw [a1]; omega)
    have t : (mk ((netOf tr ts).bl (sct ts s.y j)) e).testBit (p-116) = true :=
      (mk_bit _ _ _).mpr ⟨i,hi,by change idt _ _ _ - 116 = _; rw [eq, a1]⟩
    have := congrArg (fun X => Nat.testBit X (p-116)) free
    simp only [Nat.testBit_and, a2, t, Nat.zero_testBit] at this
    contradiction

theorem ln_at {PR y e : Nat} (hy : y < 40320) (he : e < 7) :
    ln PR (rw_ tr y) e = ps PR ((netOf tr ts).bl y) e + 2^14 * co (rw_ tr y) e := by
  refine ln_eq (fun i _ => ok.id_col _ (by omega) _ (Nat.mod_lt _ (by decide))) ?_ he
    (fun i _ => ok.id_lo _ (by omega) _ (Nat.mod_lt _ (by decide)))
  intro i hi i' hi' h
  have := ok.id_ne (y/7) (by omega) _ (Nat.mod_lt _ (by decide)) _ (Nat.mod_lt _ (by decide)) h
  omega
end

attribute [local irreducible] pk

/-- the prices of a row are small -/
def Small (N : Net) (PR : Nat) : Prop := ∀ y < 40320, ps PR (N.bl y) 6 ≤ 16383

section
variable {tr ts : T} (ok : Tab tr ts) {PR : Nat} (sm : Small (netOf tr ts) PR) {x : Nat} (hx : x < 40320)
include ok sm hx

theorem ps_small {j e : Nat} (hj : j < 5) (he : e < 7) : ps PR ((netOf tr ts).bl (sct ts x j)) e < 2^14 := by
  have a := sm _ (ok.sc_lt x hx j hj)
  have b := ps_mono PR ((netOf tr ts).bl (sct ts x j)) (show e ≤ 6 by omega)
  omega

theorem lane_lt {i : Nat} (hi : i < 35) : ln PR (rw_ tr (sct ts x (i/7))) (i%7) < 2^107 := by
  rw [ln_at ok (ok.sc_lt x hx _ (by omega)) (by omega)]
  have a := ps_small ok sm hx (j := i/7) (e := i%7) (by omega) (by omega)
  have b := co_lt (rw_ tr (sct ts x (i/7))) (i%7)
  norm_num at *
  omega

theorem xM_eq : xM tr ts PR x = 2^16 * pk 107 36 (fun i => 16383 + 2^14 * (if i < 35 then co (rw_ tr (sct ts x (i/7))) (i%7) else 0)) := by
  have key : ∀ a b : Nat, a = pk 107 35 (fun _ => 0 + 2^14 * (2^88-1)) → b = pk 107 36 (fun _ => 16383) →
      Nat.shiftLeft (Nat.add (Nat.land (xL tr ts PR x) a) b) 16 = 2^16 * pk 107 36 (fun i => 16383 + 2^14 * (if i < 35 then co (rw_ tr (sct ts x (i/7))) (i%7) else 0)) := by
    rintro _ _ rfl rfl
    have ch : ∀ a b c : Nat, Nat.add (Nat.land a b) c = (a &&& b) + c := fun _ _ _ => rfl
    rw [shl, xL_eq, ch]
    rw [pk_land _ _ (fun i hi => lane_lt ok sm hx hi) (fun i _ => by norm_num)]
    have z : ∀ N, N = N + 2^(107*35) * 0 := by intro N; simp
    rw [z (pk 107 35 _), pk_top, ← pk_add]
    congr 1
    apply pk_congr
    intro i hi
    by_cases h : i < 35
    · rw [if_pos h, if_pos h, ln_at ok (ok.sc_lt x hx _ (by omega)) (by omega),
        land_split (ps_small ok sm hx (by omega) (by omega)) (by norm_num), Nat.and_zero, Nat.zero_add, Nat.and_two_pow_sub_one_eq_mod,
        Nat.mod_eq_of_lt (co_lt _ _), Nat.add_comm]
    · rw [if_neg h, if_neg h, Nat.zero_add, Nat.mul_zero, Nat.add_zero]
  exact key _ _ (by decide +kernel) (by decide +kernel)

theorem xC_eq (kap G : Nat) : xC tr ts PR kap G x = 2^16 * pk 107 36 (fun i =>
    2^106 + 8190 - (if i < 35 then kap else G) + (if i < 35 then ps PR ((netOf tr ts).bl (sct ts x (i/7))) (i%7) else 0)) := by
  have key : ∀ a b c : Nat, a = pk 107 35 (fun _ => 16383 + 2^14 * 0) → b = pk 107 35 (fun _ => 1) → c = 2^106 + 8190 →
      Nat.shiftLeft (Nat.add (Nat.land (xL tr ts PR x) a) (Nat.add (Nat.mul b (Nat.sub c kap)) (Nat.shiftLeft (Nat.sub c G) 3745))) 16 =
      2^16 * pk 107 36 (fun i => 2^106 + 8190 - (if i < 35 then kap else G) + (if i < 35 then ps PR ((netOf tr ts).bl (sct ts x (i/7))) (i%7) else 0)) := by
    rintro _ _ _ rfl rfl rfl
    have ch : ∀ a b c d e : Nat, Nat.add (Nat.land a b) (Nat.add (Nat.mul c d) e) = (a &&& b) + (c * d + e) := fun _ _ _ _ _ => rfl
    have cs : ∀ a b : Nat, Nat.sub a b = a - b := fun _ _ => rfl
    rw [shl, shl, xL_eq, ch, cs, cs]
    rw [pk_land _ _ (fun i hi => lane_lt ok sm hx hi) (fun i _ => by norm_num), Nat.mul_comm (pk 107 35 _) _, pk_one]
    have z : ∀ N, N = N + 2^(107*35) * 0 := by intro N; simp
    rw [show (3745:Nat) = 107*35 by rfl, pk_top, z (pk 107 35 _), pk_top, ← pk_add]
    congr 1
    apply pk_congr
    intro i hi
    by_cases h : i < 35
    · rw [if_pos h, if_pos h, if_pos h, if_pos h, ln_at ok (ok.sc_lt x hx _ (by omega)) (by omega),
        land_split (ps_small ok sm hx (by omega) (by omega)) (by norm_num), Nat.and_zero, Nat.mul_zero, Nat.add_zero,
        show (16383:Nat) = 2^14-1 by rfl, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (ps_small ok sm hx (by omega) (by omega)), Nat.add_comm]
    · rw [if_neg h, if_neg h, if_neg h, if_neg h, Nat.zero_add]
      exact (Nat.add_zero _).symm
  exact key _ _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
end

theorem O36_eq : O36 = 2^16 * pk 107 36 (fun _ => 1) := by decide +kernel
theorem H36_eq : H36 = 2^16 * pk 107 36 (fun _ => 2^106) := by decide +kernel

theorem land_up (a b : Nat) : (2^16 * a) &&& (2^16 * b) = 2^16 * (a &&& b) := by
  have := land_split (W := 16) (a := 0) (b := 0) (x := a) (y := b) (by decide) (by decide)
  simpa using this

theorem pat_eq {A : Nat} {m c : Nat → Nat} (hA : A < 2^106) (hm : ∀ i < 36, m i < 2^107) (hc : ∀ i < 36, c i < 2^107) (hl : ∀ i < 36, A ≤ c i)
    (F C M S : Nat) (eA : (S &&& F) % (2^102-1) = A) (eM : M = 2^16 * pk 107 36 m) (eC : C = 2^16 * pk 107 36 c) :
    pat F C M S = 2^16 * pk 1 36 (fun i => (c i - (A &&& m i)) / 2^106) := by
  have key : ∀ a b : Nat, a = 2^102-1 → b = 2^53-1 →
      Nat.mod (Nat.land (Nat.sub C (Nat.land (Nat.mul (Nat.mod (Nat.land S F) a) O36) M)) H36) b = 2^16 * pk 1 36 (fun i => (c i - (A &&& m i)) / 2^106) := by
    rintro _ _ rfl rfl
    change ((C - (((S &&& F) % (2^102-1) * O36) &&& M)) &&& H36) % (2^53-1) = _
    rw [eA, eC, eM, O36_eq, H36_eq, Nat.mul_left_comm, pk_one, land_up, ← Nat.mul_sub, pk_land, ← pk_sub, land_up, pk_land, ← flags (le_refl _)]
    · refine congrArg (fun X => 2^16 * X % (2^53-1)) (pk_congr ?_)
      intro i hi
      have b : c i - (A &&& m i) < 2^106 * 2 := by have := hc i hi; norm_num at *; omega
      generalize c i - (A &&& m i) = X at *
      have : X = X % 2^106 + 2^106 * (X / 2^106) := (Nat.mod_add_div X _).symm
      have e : X &&& 2^106 = (X % 2^106 + 2^106 * (X / 2^106)) &&& (0 + 2^106 * 1) := by rw [← this]; simp
      have p : 0 < 2^106 := by positivity
      rw [e, land_split (Nat.mod_lt _ p) p]
      have q : X / 2^106 < 2 := Nat.div_lt_of_lt_mul b
      have : X / 2^106 = 0 ∨ X / 2^106 = 1 := by omega
      rcases this with h|h <;> rw [h] <;> simp
    · intro i hi
      have := hc i hi
      have : (c i - (A &&& m i)) / 2^106 < 2 := Nat.div_lt_of_lt_mul (by norm_num at *; omega)
      omega
    · intro i hi; have := hc i hi; omega
    · intro i hi; norm_num
    · intro i hi; exact le_trans Nat.and_le_left (hl i hi)
    · intro i hi; exact lt_trans hA (by norm_num)
    · intro i hi; exact hm i hi
  exact key _ _ (by decide) (by decide)

end K8
