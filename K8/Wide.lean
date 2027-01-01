import K8.Walk
import K8.Rules

/-! The search to the right with sums of any size: a plain search, one state after the other. -/
namespace K8
open SuperpermLowerBounds Hunter PreimageChain IntervalBound
set_option exponentiation.threshold 90000
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

def AllowedW (N : Net) (r : Rule) (s : State) (k e : Nat) : Prop :=
  s.used &&& mk (N.bl (N.sc s.y k)) e = 0 ∧ r.kap < s.z + ps r.PR (N.bl (N.sc s.y k)) e ∧ r.al s.u e = true

/-- No walk from this state goes wrong. -/
inductive GoodW (N : Net) (r : Rule) : State → Prop
  | ok (s : State) (small : s.z + r.G ≤ 8191) (g : Good N r s) : GoodW N r s
  | mk (s : State) (here : r.fl s.u = true → s.z ≤ r.G)
      (next : ∀ k < 5, ∀ e < 7, AllowedW N r s k e → GoodW N r (nextS N r s k e)) : GoodW N r s

noncomputable section
/-- `f` for every bit of `c` -/
def bitsW (f : Nat → Bool) : Nat → Nat → Bool :=
  @Nat.rec (fun _ => Nat → Bool) (fun _ => false) (fun _ r c => @Nat.rec (fun _ => Bool) true
    (fun k _ => ev (Nat.gcd (Nat.succ k) (Nat.pow 2 52)) fun g => and (f g) (ev (Nat.sub (Nat.succ k) g) r)) c)
/-- the sum of the state `S` plus `h`, up to 4096 in the state and the rest beside it -/
def normW (h S : Nat) (f : Nat → Nat → Bool) : Bool :=
  ev (Nat.land (Nat.shiftRight S 102) 16383) fun c => ev (Nat.add (Nat.sub 8191 c) h) fun t => ev (Nat.sub t 4096) fun h' =>
    ev (Nat.sub (Nat.add S (Nat.mul (Nat.sub 8191 (Nat.sub t h')) (Nat.pow 2 102))) (Nat.mul c (Nat.pow 2 102))) fun S' => f h' S'
def nextW (P : Nat → Nat → Nat) (X : Nat → Nat) (m : Nat) (r : Nat → Nat → Bool) (h S : Nat) : Bool :=
  normW h S fun h' S' => @Nat.rec (fun _ => Bool) (node P X m S') (fun k _ => r (Nat.succ k) S') h'
def wide (P : Nat → Nat → Nat) (X : Nat → Nat) (m : Nat) : Nat → Nat → Nat → Bool :=
  @Nat.rec (fun _ => Nat → Nat → Bool) (fun _ _ => false) (fun _ r h S =>
    ev (Nat.land S 65535) fun x => ev (P (Nat.pred x) S) fun p => and (Nat.testBit p 51).not
      (bitsW (fun g => ev (Nat.add S (X (Nat.add g x))) fun S' => nextW P X m r h S') 40 p))
end

theorem bitsW_ok {f : Nat → Bool} (n : Nat) : ∀ c, c < 2^52 → bitsW f n c = true → ∀ j, c.testBit j = true → f (2^j) = true := by
  induction n with
  | zero => intro c _ h; exact absurd h (by change ¬ (false = true); decide)
  | succ n ih =>
    intro c hc h j bit
    cases c with
    | zero => simp at bit
    | succ k =>
      have h : ev (Nat.gcd (k+1) (2^52)) (fun g => and (f g) (ev (Nat.sub (k+1) g) (bitsW f n))) = true := h
      rw [ev_eq, ev_eq] at h
      obtain ⟨a,h⟩ := and_t.mp h
      obtain ⟨e,he,g,b,rest⟩ := low_bit (Nat.succ_ne_zero k) hc
      rw [g] at a h
      by_cases q : j = e
      · subst q; exact a
      · refine ih _ (lt_of_le_of_lt (Nat.sub_le _ _) hc) h j ?_
        have b2 := rest j
        rw [bit] at b2
        simpa [q] using b2

theorem shiftK (A c n K K' D E : Nat) (h : K' = K) : Nat.sub (Nat.add (A + c*K + D + E) (Nat.mul n K')) (Nat.mul c K') = A + n*K + D + E := by
  subst h
  change A + c*K' + D + E + n*K' - c*K' = _
  omega

theorem normW_ok {h : Nat} {s : State} (hs : s.Fits) {f : Nat → Nat → Bool} (yes : normW h s.code f = true) :
    ∃ h' z', z' + h' = s.z + h ∧ z' ≤ 4096 ∧ (h' = 0 ∨ z' = 4096) ∧ f h' (⟨s.used,s.u,z',s.y⟩ : State).code = true := by
  have c : Nat.land (Nat.shiftRight s.code 102) 16383 = 8191 - s.z := by
    obtain ⟨l,hl,e⟩ := code_split hs
    change (s.code >>> 102) &&& (2^14-1) = _
    rw [Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow, e, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hl, Nat.zero_add,
      Nat.add_mul_mod_self_left]
    exact Nat.mod_eq_of_lt (by norm_num; omega)
  unfold normW at yes
  simp only [ev_eq, c] at yes
  have hz := hs.z
  refine ⟨s.z + h - 4096, s.z + h - (s.z + h - 4096), by omega, by omega, by omega, ?_⟩
  have t : Nat.add (Nat.sub 8191 (8191 - s.z)) h = s.z + h := by
    change 8191 - (8191 - s.z) + h = _
    omega
  rw [t] at yes
  have key : ∀ M Z K, M = 8191 → Z = 4096 → K = 2^102 →
      f (Nat.sub (s.z+h) Z) (Nat.sub (Nat.add s.code (Nat.mul (Nat.sub M (Nat.sub (s.z+h) (Nat.sub (s.z+h) Z))) K)) (Nat.mul (8191 - s.z) K)) = true →
      f (s.z+h-4096) (⟨s.used,s.u,s.z + h - (s.z + h - 4096),s.y⟩ : State).code = true := by
    intro M Z K hM hZ hK yes
    unfold State.code at yes ⊢
    rw [← hM, ← hZ, ← hK] at *
    rw [shiftK _ _ _ _ _ _ _ rfl] at yes
    exact yes
  exact key 8191 4096 (Nat.pow 2 102) rfl rfl rfl yes

section
variable {N : Net} {r : Rule} {P : Nat → Nat → Nat} {X : Nat → Nat} (su : Abs N r P X) (hG : r.G ≤ 4095) (hk : r.kap ≤ 4095)
  (hs : ∀ y < 40320, ∀ k < 5, ∀ e < 7, ps r.PR (N.bl (N.sc y k)) e ≤ r.kap + 4095)
include su hG hk hs

omit hk hs in
theorem nextW_ok {m : Nat} {f : Nat → Nat → Bool}
    (ih : ∀ (s : State) (h : Nat), s.Fits → 0 < h → s.z = 4096 → f h s.code = true → GoodW N r ⟨s.used,s.u,s.z+h,s.y⟩)
    {s : State} (h : Nat) (hf : s.Fits) (yes : nextW P X m f h s.code = true) : GoodW N r ⟨s.used,s.u,s.z+h,s.y⟩ := by
  obtain ⟨h',z',e,le,o,yes⟩ := normW_ok hf yes
  have ff : (⟨s.used,s.u,z',s.y⟩ : State).Fits := ⟨hf.used,hf.u,by dsimp only; omega,hf.y⟩
  rw [← e]
  cases h' with
  | zero =>
    exact GoodW.ok _ (by dsimp only; omega) (node_good su ff yes)
  | succ k => exact ih ⟨s.used,s.u,z',s.y⟩ (k+1) ff (by omega) (by dsimp only; omega) yes

theorem wide_ok {m : Nat} (n : Nat) : ∀ (s : State) (h : Nat), s.Fits → 0 < h → s.z = 4096 → wide P X m n h s.code = true →
    GoodW N r ⟨s.used,s.u,s.z+h,s.y⟩ := by
  induction n with
  | zero => intro s h _ _ _ yes; exact absurd yes (by change ¬ (false = true); decide)
  | succ n ih =>
    intro s h f h0 sz yes
    have yes : ev (Nat.land s.code 65535) (fun x => ev (P (Nat.pred x) s.code) fun p => and (Nat.testBit p 51).not
      (bitsW (fun g => ev (Nat.add s.code (X (Nat.add g x))) fun S' => nextW P X m (wide P X m n) h S') 40 p)) = true := yes
    rw [ev_eq, ev_eq, low16, State.code_y f] at yes
    obtain ⟨a,yes⟩ := and_t.mp yes
    have a := not_t.mp a
    refine GoodW.mk _ ?_ ?_
    · intro fl
      exfalso
      have := su.top s f fl (by omega)
      rw [show Nat.pred (s.y+1) = s.y from rfl] at a
      rw [show (16+35:Nat) = 51 from rfl, a] at this
      contradiction
    · intro k hk' e he al
      obtain ⟨free,big,al⟩ := al
      have cap := hs s.y f.y k hk' e he
      have al' : Allowed N r s k e := ⟨free,by omega,by omega,al⟩
      have b := bitsW_ok 40 _ (su.le s f) yes _ (su.row s f k e hk' he al')
      rw [ev_eq] at b
      have b : nextW P X m (wide P X m n) h (s.code + X (Nat.add (2^(16+(7*k+e))) (s.y+1))) = true := b
      rw [su.crow s f k e hk' he al'] at b
      have g := nextW_ok su hG ih h (su.nfits s f k e hk' he al') b
      have e1 : (nextS N r s k e).z + h = s.z + h + ps r.PR (N.bl (N.sc s.y k)) e - r.kap := by
        change s.z + ps r.PR (N.bl (N.sc s.y k)) e - r.kap + h = _
        omega
      rw [e1] at g
      exact g
end

theorem walkW {d : Dir} {r : Rule} {U : Nat} (hG : r.G ≤ 4096)
    (hs : ∀ v : Vtx 8, ps r.PR (d.N.bl (ix v)) 6 ≤ r.kap + 4095) (L : List R) {x : R} {s : State} {O : Vtx 8 → Prop} (lx : 1 ≤ x.len)
    (good : GoodW d.N r s) (hy : s.y = ix (d.last x)) (rep : Rep U s.used (fun o => o ∈ x.entries ∨ O o))
    (h : Loose U (fun o => o ∈ x.entries ∨ O o) L) (fo : Follows d x L) (uok : Uok r s.u L)
    (H : ∀ a b, L = a ++ b → a ≠ [] → 0 < (s.z:Int) + total' (score r.PR r.kap) a ∨ total' (score r.PR r.kap) b ≤ r.G)
    (Hz : ∀ a b c, L = a ++ (b ++ c) → total' (score r.PR r.kap) b ≤ r.G) :
    (s.z:Int) + total' (score r.PR r.kap) L ≤ r.G := by
  induction L generalizing x s O with
  | nil =>
    rcases good with ⟨_,small,g⟩|⟨_,here,_⟩
    · exact walk hG hs _ lx g hy rep h fo uok H (Or.inr fun a b e => by have := Hz [] a b e; omega)
    have := here uok
    simp only [total', List.map_nil, List.sum_nil]
    omega
  | cons y t ih =>
    rcases good with ⟨_,small,g⟩|⟨_,here,next⟩
    · exact walk hG hs _ lx g hy rep h fo uok H (Or.inr fun a b e => by have := Hz [] a b e; omega)
    obtain ⟨j,hj,e⟩ := d.sc_ok x y fo.1 (next_apart lx h)
    have sz := h.lens y (by simp)
    have p := row_ps (d := d) r.PR sz.1 sz.2
    have b := row_bit (d := d) sz.1 sz.2
    rw [← hy] at e
    rw [← e] at p b
    have cons : total' (score r.PR r.kap) (y::t) = score r.PR r.kap y + total' (score r.PR r.kap) t := by simp [total']
    have sy : score r.PR r.kap y = -(r.kap:Int) + (ps r.PR (d.N.bl (d.N.sc s.y j)) (y.len-1) : Int) := by rw [p, score]
    have one : total' (score r.PR r.kap) [y] = score r.PR r.kap y := by simp [total']
    by_cases big : r.kap < s.z + ps r.PR (d.N.bl (d.N.sc s.y j)) (y.len-1)
    · have free : s.used &&& mk (d.N.bl (d.N.sc s.y j)) (y.len-1) = 0 := by
        apply Nat.eq_of_testBit_eq
        intro i
        rw [Nat.testBit_and, Nat.zero_testBit]
        by_contra no
        simp only [Bool.not_eq_false, Bool.and_eq_true] at no
        obtain ⟨a,ha,q⟩ := (b i).mp no.2
        have u := no.1
        rw [← q] at u
        rcases rep a u with g|⟨o,ho,k⟩
        · rw [h.free y (by simp) a ha] at g; contradiction
        · exact k (h.away y (by simp) a ha o ho)
      have g := next j hj (y.len-1) (by omega) ⟨free,big,uok.1⟩
      have zz : ((nextS d.N r s j (y.len-1)).z : Int) = s.z + score r.PR r.kap y := by
        rw [sy]; unfold nextS; dsimp only; omega
      have := ih (s := nextS d.N r s j (y.len-1)) (x := y) (O := fun o => o ∈ x.entries ∨ O o) sz.1 g
        (by unfold nextS; dsimp only; rw [e]; exact d.ls_ok y sz.1 sz.2)
        (by
          intro v hv
          unfold nextS at hv
          dsimp only at hv
          rw [add_or _ _ free, Nat.testBit_or, Bool.or_eq_true] at hv
          rcases hv with hv|hv
          · rcases rep v hv with q|⟨o,ho,k⟩
            · exact Or.inl q
            · exact Or.inr ⟨o,Or.inr ho,k⟩
          · obtain ⟨a,ha,q⟩ := (b _).mp hv
            exact Or.inr ⟨a,Or.inl ha,fun k => cl_ne k q⟩)
        h.tail fo.2 uok.2
        (by
          intro a b hab ne
          have := H (y::a) b (by rw [hab]; rfl) (by simp)
          have c : total' (score r.PR r.kap) (y::a) = score r.PR r.kap y + total' (score r.PR r.kap) a := by simp [total']
          rw [c] at this
          rw [zz]
          omega)
        (by intro a b c hab; exact Hz (y::a) b c (by rw [hab]; rfl))
      rw [zz] at this
      rw [cons]
      omega
    · rcases H [y] t rfl (by simp) with q|q
      · rw [one, sy] at q; omega
      · rw [cons, sy]; omega

end K8
