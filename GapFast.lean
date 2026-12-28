import GapOwn

/-!
# The checks of the stretches in raw operations

`wordsF` does what `wordsB` does, on certificates written as numbers. It uses the raw operations on `Nat` and
raw literals, so that a kernel need not unfold instances, and evaluates every number it looks up once.
-/

namespace SuperpermLowerBounds.Tropic.GapA

open S GapPack GapEval Gap

/-- `f n`, with `n` evaluated first. -/
noncomputable def ev {α : Type} (n : Nat) (f : Nat → α) : α := Nat.rec (f (nat_lit 0)) (fun m _ => f (Nat.succ m)) n

@[simp] theorem ev_eq {α : Type} (n : Nat) (f : Nat → α) : ev n f = f n := by cases n <;> rfl

def sliceF (x a n : Nat) : Nat :=
  Nat.mod (Nat.shiftRight x (Nat.mul (nat_lit 40) a)) (Nat.pow (nat_lit 2) (Nat.mul (nat_lit 40) n))

theorem sliceF_eq (x a n : Nat) : sliceF x a n = slice x a n := rfl

def bltF (a b : Nat) : Bool := Nat.ble (Nat.succ a) b

def cutF (c' c : Nat) : Bool := and (Nat.ble c' c) (or (bltF c (nat_lit 32)) (Nat.ble (nat_lit 32) c'))

theorem cutF_eq (c' c : Nat) : cutF c' c = cutB c' c := rfl

def sufF (cj ci j' j : Nat) : Bool :=
  or (Nat.beq j' (nat_lit 0)) (and (Nat.ble j' j) (and (cutF (fldF cj (nat_lit 0)) (fldF ci (Nat.sub j j')))
    (Nat.beq (sliceF cj (nat_lit 1) (Nat.sub j' (nat_lit 1)))
      (sliceF ci (Nat.succ (Nat.sub j j')) (Nat.sub j' (nat_lit 1))))))

theorem sufF_eq (D : Dat) (i' j' i j : Nat) : sufF (D.C i') (D.C i) j' j = sufB D i' j' i j := rfl

def okF (D : Dat) (i j : Nat) : Bool := and (bltF i D.nC) (and (Nat.ble (D.st i) j) (Nat.ble j (D.len i)))

/-- `x + A * gn g ≤ y + ls g`, with `A = 2 cn`, `B = 2 q` and `B' = 4 q`. -/
def costF (A B B' x g y : Nat) : Bool :=
  cond (bltF g (nat_lit 32)) (Nat.ble (Nat.add x (Nat.mul A (Nat.succ g))) (Nat.add y B))
    (Nat.ble (Nat.add x (Nat.mul A (Nat.sub g (nat_lit 31)))) (Nat.add y B'))

theorem costF_eq (p : P) (x g y : Nat) : costF (2 * p.cn) (2 * p.q) (4 * p.q) x g y =
    Nat.ble (x + 2 * p.cn * gn g) (y + ls p.q g) := by
  have h : bltF g (nat_lit 32) = Nat.blt g 32 := rfl
  unfold costF gn ls
  rw [h]
  cases Nat.blt g 32 <;> rfl

noncomputable def tgF (D : Dat) (A B B' cx j x : Nat) (t : Tg) : Bool :=
  Tg.rec (fun g i' j' => ev (D.C i') fun cj =>
    and (okF D i' j') (and (bltF (nat_lit 0) j') (and
      (cond (Nat.beq j' (nat_lit 1)) (cutF (fldF cj (nat_lit 0)) g)
        (ev (Nat.sub j' (nat_lit 1)) fun j1 => and (Nat.beq (fldF cj j1) g) (sufF cj cx j1 j)))
      (costF A B B' x g (fldF (D.V i') j'))))) t

theorem tgF_eq (p : P) (D : Dat) (i j x : Nat) (t : Tg) :
    tgF D (2 * p.cn) (2 * p.q) (4 * p.q) (D.C i) j x t = tgB p D i j x t := by
  cases t with | mk g i' j' =>
  simp only [tgF, ev_eq, costF_eq]
  rfl

noncomputable def anyF (f : Tg → Bool) (l : List Tg) : Bool :=
  List.rec (motive := fun _ => Bool) false (fun t _ ih => or (f t) ih) l

theorem anyF_eq (f : Tg → Bool) (l : List Tg) : anyF f l = l.any f := by
  induction l with
  | nil => rfl
  | cons t l ih => rw [List.any_cons, ← ih]; rfl

noncomputable def gapF (D : Dat) (A B B' cx j x : Nat) (l : List Tg) (nx g : Nat) : Bool :=
  or (Nat.beq (Nat.succ g) nx) (or (costF A B B' x g A)
    (anyF (fun t => and (Nat.beq (Tg.rec (fun g _ _ => g) t) g) (tgF D A B B' cx j x t)) l))

theorem gapF_imp {p : P} {D : Dat} {i j x : Nat} {l : List Tg} {nx g : Nat} (via : Bool) (nx' : Nat)
    (h : gapF D (2 * p.cn) (2 * p.q) (4 * p.q) (D.C i) j x l nx g = true) :
    gapB p D i j x via l nx nx' g = true := by
  unfold gapF at h
  rw [anyF_eq, costF_eq] at h
  simp only [tgF_eq] at h
  unfold gapB
  rw [Bool.or_eq_true, Bool.or_eq_true] at h ⊢
  rcases h with h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (by rw [Bool.or_eq_true]; exact Or.inr h))

noncomputable def allF (f : Nat → Bool) (n : Nat) : Bool :=
  Nat.rec (motive := fun _ => Bool) true (fun m ih => and (f m) ih) n

theorem allF_eq (f : Nat → Bool) (n : Nat) : allF f n = allBelow f n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h : allF f (n + 1) = (f n && allF f n) := rfl
    rw [h, ih, GapEval.allBelow]

/-- The letter before the next one of the word, or the same. -/
def skF (nx n : Nat) : Nat := cond (Nat.beq n nx) (Nat.sub n (nat_lit 1)) n

/-- The letters below `n`, from the largest on: the next letter of the word, then the targets in `l` one by one, until
a letter can go to the start. Then all smaller letters can. -/
noncomputable def mrgF (D : Dat) (A B B' cx j x nx : Nat) (l : List Tg) (n : Nat) : Bool :=
  List.rec (motive := fun _ => Nat → Bool)
    (fun n => ev (skF nx n) fun n' => or (Nat.beq n' (nat_lit 0)) (costF A B B' x (Nat.sub n' (nat_lit 1)) A))
    (fun t _ ih n => ev (skF nx n) fun n' => and (Nat.beq (Nat.succ (Tg.rec (fun g _ _ => g) t)) n')
      (and (tgF D A B B' cx j x t) (ev (Nat.sub n' (nat_lit 1)) ih))) l n

theorem cost_mono {p : P} {x g g' : Nat} (h : g ≤ g') (h' : g' < 32 ∨ 32 ≤ g)
    (hc : costF (2 * p.cn) (2 * p.q) (4 * p.q) x g' (2 * p.cn) = true) :
    costF (2 * p.cn) (2 * p.q) (4 * p.q) x g (2 * p.cn) = true := by
  rw [costF_eq, Nat.ble_eq] at hc ⊢
  by_cases h1 : g' < 32
  · rw [gn_lt h1, ls_lt h1] at hc
    rw [gn_lt (by omega), ls_lt (by omega)]
    have := Nat.mul_le_mul_left (2 * p.cn) (show g + 1 ≤ g' + 1 by omega)
    omega
  · rw [gn_ge h1, ls_ge h1] at hc
    rw [gn_ge (by omega), ls_ge (by omega)]
    have := Nat.mul_le_mul_left (2 * p.cn) (show g - 31 ≤ g' - 31 by omega)
    omega

theorem skF_spec {nx n g : Nat} (h : g < n) : g + 1 = nx ∨ g < skF nx n := by
  unfold skF
  cases h0 : Nat.beq n nx with
  | true =>
    have := Nat.eq_of_beq_eq_true h0
    show _ ∨ g < n - 1
    omega
  | false => exact Or.inr h

theorem skF_le (nx n : Nat) : skF nx n ≤ n := by
  unfold skF
  cases Nat.beq n nx with
  | true => exact Nat.sub_le _ _
  | false => exact le_refl _

theorem mrgF_spec {p : P} {D : Dat} {cx j x nx : Nat} : ∀ (l : List Tg) (n : Nat), n ≤ 32 →
    mrgF D (2 * p.cn) (2 * p.q) (4 * p.q) cx j x nx l n = true → ∀ g < n,
      g + 1 = nx ∨ costF (2 * p.cn) (2 * p.q) (4 * p.q) x g (2 * p.cn) = true ∨
        ∃ t ∈ l, t.g = g ∧ tgF D (2 * p.cn) (2 * p.q) (4 * p.q) cx j x t = true
  | [], n, hn, h, g, hg => by
    have h : (ev (skF nx n) fun n' => (Nat.beq n' 0 || costF (2 * p.cn) (2 * p.q) (4 * p.q) x (n' - 1) (2 * p.cn))) = true := h
    rw [ev_eq, Bool.or_eq_true] at h
    have h2 := skF_le nx n
    rcases skF_spec (nx := nx) hg with h1 | h1
    · exact Or.inl h1
    · rcases h with h | h
      · have := Nat.eq_of_beq_eq_true h; omega
      · exact Or.inr (Or.inl (cost_mono (by omega) (by omega) h))
  | t :: l, n, hn, h, g, hg => by
    have h : (ev (skF nx n) fun n' => (Nat.beq (t.g + 1) n' && (tgF D (2 * p.cn) (2 * p.q) (4 * p.q) cx j x t &&
      ev (n' - 1) fun n => mrgF D (2 * p.cn) (2 * p.q) (4 * p.q) cx j x nx l n))) = true := h
    rw [ev_eq, ev_eq, Bool.and_eq_true, Bool.and_eq_true] at h
    obtain ⟨h3, h4, h5⟩ := h
    have h3 := Nat.eq_of_beq_eq_true h3
    have h2 := skF_le nx n
    rcases skF_spec (nx := nx) hg with h1 | h1
    · exact Or.inl h1
    · by_cases h6 : t.g = g
      · exact Or.inr (Or.inr ⟨t, List.mem_cons_self, h6, h4⟩)
      · rcases mrgF_spec l _ (by omega) h5 g (by omega) with h7 | h7 | ⟨t', h7, h8⟩
        · exact Or.inl h7
        · exact Or.inr (Or.inl h7)
        · exact Or.inr (Or.inr ⟨t', List.mem_cons_of_mem _ h7, h8⟩)

theorem mrgF_gapF {p : P} {D : Dat} {cx j x nx : Nat} {l : List Tg} {n : Nat} (hn : n ≤ 32)
    (h : mrgF D (2 * p.cn) (2 * p.q) (4 * p.q) cx j x nx l n = true) : ∀ g < n,
    gapF D (2 * p.cn) (2 * p.q) (4 * p.q) cx j x l nx g = true := by
  intro g hg
  unfold gapF
  rw [anyF_eq, Bool.or_eq_true, Bool.or_eq_true]
  rcases mrgF_spec l n hn h g hg with h | h | ⟨t, h1, h2, h3⟩
  · subst h; exact Or.inl (Nat.beq_refl _)
  · exact Or.inr (Or.inl h)
  · refine Or.inr (Or.inr (List.any_eq_true.mpr ⟨t, h1, ?_⟩))
    rw [Bool.and_eq_true]
    subst h2
    exact ⟨Nat.beq_refl _, h3⟩

/-- `f g` for every letter that fits; if `via` holds, only the letter `nx' - 1` needs it. The quick tests `m`
and `c` come first. -/
noncomputable def fitF (k3 L : Nat) (via : Bool) (nx' : Nat) (m c : Nat → Bool) (f : Nat → Bool) : Bool :=
  Bool.rec
    (and (ev (Nat.div (Nat.succ L) k3) fun n => or (and (Nat.ble n (nat_lit 32)) (m n)) (allF f n))
      (ev (Nat.div (Nat.succ (Nat.succ L)) k3) fun n => or (c (Nat.add n (nat_lit 31))) (allF (fun g => f (Nat.add g (nat_lit 32))) n)))
    (or (Nat.beq nx' (nat_lit 0)) (ev (Nat.sub nx' (nat_lit 1)) fun g => or (cond (bltF g (nat_lit 32))
      (bltF (Nat.succ L) (Nat.mul k3 (Nat.succ g)))
      (bltF (Nat.succ (Nat.succ L)) (Nat.mul k3 (Nat.sub g (nat_lit 31))))) (f g))) via

theorem allBelow_of {f : Nat → Bool} : ∀ {n : Nat}, (∀ i < n, f i = true) → allBelow f n = true
  | 0, _ => rfl
  | n + 1, h => by
    rw [allBelow, h n (by omega)]
    exact allBelow_of fun i hi => h i (by omega)

theorem fitF_imp {p : P} {D : Dat} {i j x L : Nat} {l : List Tg} {via : Bool} {nx nx' : Nat} (hk : 11 ≤ p.k)
    (hL : L < 256)
    (h : fitF (p.k - 3) L via nx' (mrgF D (2 * p.cn) (2 * p.q) (4 * p.q) (D.C i) j x nx l)
      (fun g => costF (2 * p.cn) (2 * p.q) (4 * p.q) x g (2 * p.cn)) (gapF D (2 * p.cn) (2 * p.q) (4 * p.q) (D.C i) j x l nx) = true) :
    fitsB p.k L (gapB p D i j x via l nx nx') = true := by
  cases via with
  | false =>
    have h : ((ev ((L + 1) / (p.k - 3)) fun n => ((Nat.ble n 32 && mrgF D (2 * p.cn) (2 * p.q) (4 * p.q) (D.C i) j x nx l n) ||
        allF (gapF D (2 * p.cn) (2 * p.q) (4 * p.q) (D.C i) j x l nx) n)) &&
      (ev ((L + 2) / (p.k - 3)) fun n => (costF (2 * p.cn) (2 * p.q) (4 * p.q) x (n + 31) (2 * p.cn) ||
        allF (fun g => gapF D (2 * p.cn) (2 * p.q) (4 * p.q) (D.C i) j x l nx (g + 32)) n))) = true := h
    rw [ev_eq, ev_eq, Bool.and_eq_true, Bool.or_eq_true, Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq] at h
    unfold fitsB
    rw [Bool.and_eq_true]
    refine ⟨allBelow_of fun g hg => gapF_imp _ _ ?_, allBelow_of fun g hg => gapF_imp _ _ ?_⟩
    · rcases h.1 with h1 | h1
      · exact mrgF_gapF h1.1 h1.2 g hg
      · rw [allF_eq] at h1; exact allBelow_spec h1 g hg
    · rcases h.2 with h1 | h1
      · unfold gapF
        rw [cost_mono (by omega) (by omega) h1]
        simp
      · rw [allF_eq] at h1; exact allBelow_spec h1 g hg
  | true =>
    have h : (Nat.beq nx' 0 || ev (nx' - 1) fun g => (cond (Nat.blt g 32)
      (Nat.blt (L + 1) ((p.k - 3) * (g + 1))) (Nat.blt (L + 2) ((p.k - 3) * (g - 31)))) ||
        gapF D (2 * p.cn) (2 * p.q) (4 * p.q) (D.C i) j x l nx g) = true := h
    rw [ev_eq] at h
    have key : ∀ g, (g < 32 ∧ (p.k - 3) * (g + 1) ≤ L + 1 ∨ 32 ≤ g ∧ (p.k - 3) * (g - 31) ≤ L + 2) →
        gapB p D i j x true l nx nx' g = true := by
      intro g hg
      by_cases h0 : g + 1 = nx'
      · subst h0
        rw [Nat.add_sub_cancel, Bool.or_eq_true, Bool.or_eq_true] at h
        rcases h with h | h | h
        · exact absurd (Nat.eq_of_beq_eq_true h) (by omega)
        · exfalso
          rcases hg with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rw [show Nat.blt g 32 = true by simpa using h1, Bool.cond_true, Nat.blt_eq] at h; omega
          · rw [show Nat.blt g 32 = false by rw [Bool.eq_false_iff]; intro h; rw [Nat.blt_eq] at h; omega,
              Bool.cond_false, Nat.blt_eq] at h; omega
        · exact gapF_imp _ _ h
      · have h1 : Nat.beq (g + 1) nx' = false := by
          rw [Bool.eq_false_iff]; intro h; exact h0 (Nat.eq_of_beq_eq_true h)
        unfold gapB
        rw [h1]; simp
    unfold fitsB
    rw [Bool.and_eq_true]
    refine ⟨allBelow_of fun g hg => key g (Or.inl ?_), allBelow_of fun g hg => key _ (Or.inr ?_)⟩
    · have h2 : g + 1 ≤ (L + 1) / (p.k - 3) := hg
      rw [Nat.le_div_iff_mul_le (by omega), Nat.mul_comm] at h2
      refine ⟨?_, h2⟩
      have := Nat.mul_le_mul_right (g + 1) (show 8 ≤ p.k - 3 by omega)
      omega
    · have h2 : g + 1 ≤ (L + 2) / (p.k - 3) := hg
      rw [Nat.le_div_iff_mul_le (by omega), Nat.mul_comm] at h2
      exact ⟨by omega, by rw [show g + 32 - 31 = g + 1 by omega]; exact h2⟩

noncomputable def lastF (D : Dat) (A B B' k3 bn cx qi len j i' e' : Nat) (via : Bool) (l : List Tg) : Bool :=
  ev (fldF qi j) fun q => ev (cond (Nat.beq e' (nat_lit 0)) D.RL (fldF (D.Q i') e')) fun q' =>
  ev (Nat.mod q (nat_lit 256)) fun L => ev (Nat.div q (nat_lit 256)) fun x =>
  and (or (Nat.beq j len) (Nat.beq L (Nat.mod q' (nat_lit 256))))
    (and (Nat.ble (Nat.add x (Nat.mul A (Nat.div L k3))) bn)
      (and (or (not via) (and (Nat.ble x (Nat.div q' (nat_lit 256))) (Nat.ble L (Nat.mod q' (nat_lit 256)))))
        (ev (cond (bltF j len) (Nat.succ (fldF cx j)) (nat_lit 0)) fun nx =>
        ev (cond (bltF e' (D.len i')) (Nat.succ (fldF (D.C i') e')) (nat_lit 0)) fun nx' =>
          fitF k3 L via nx' (mrgF D A B B' cx j x nx l) (fun g => costF A B B' x g A) (gapF D A B B' cx j x l nx))))

theorem lastF_imp {p : P} {D : Dat} (hk : 11 ≤ p.k) {i j : Nat} {r : Pc}
    (h : lastF D (2 * p.cn) (2 * p.q) (4 * p.q) (p.k - 3) p.bn (D.C i) (D.Q i) (D.len i) j r.i (r.j + r.m) r.via r.l = true) :
    lastB p D i j r = true := by
  unfold lastF at h
  simp only [ev_eq] at h
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at h
  obtain ⟨h1, h2, h3, h4⟩ := h
  have h5 := fitF_imp hk (Nat.mod_lt _ (by norm_num)) h4
  unfold lastB
  simp only [Bool.and_eq_true]
  exact ⟨h1, h2, h3, h5⟩

noncomputable def pcF (D : Dat) (A B B' k3 bn i cx qi len a m i' j' : Nat) (via : Bool) (l : List Tg) : Bool :=
  cond (Nat.beq j' (nat_lit 0))
    (and (Nat.beq m (nat_lit 0)) (and (not via) (lastF D A B B' k3 bn cx qi len a i' (Nat.add j' m) via l)))
    (ev (D.C i') fun cj => ev (Nat.add j' m) fun e' => ev (Nat.add a m) fun e =>
      and (okF D i' j') (and (Nat.ble e' (D.len i')) (and
        (or (bltF j' a) (and (Nat.beq j' a) (or (bltF (fldF cj (nat_lit 0)) (fldF cx (nat_lit 0)))
          (and (Nat.beq (fldF cj (nat_lit 0)) (fldF cx (nat_lit 0))) (bltF i' i)))))
        (and (sufF cj cx e' e) (and (Nat.beq (sliceF qi a m) (sliceF (D.Q i') j' m))
          (lastF D A B B' k3 bn cx qi len e i' e' via l))))))

theorem pcF_imp {p : P} {D : Dat} (hk : 11 ≤ p.k) {i a : Nat} {r : Pc}
    (h : pcF D (2 * p.cn) (2 * p.q) (4 * p.q) (p.k - 3) p.bn i (D.C i) (D.Q i) (D.len i) a r.m r.i r.j r.via r.l = true) :
    pcB p D i a r = true := by
  unfold pcF at h
  simp only [ev_eq] at h
  unfold pcB
  cases h0 : Nat.beq r.j 0 with
  | true =>
    rw [show Nat.beq r.j (nat_lit 0) = true from h0, Bool.cond_true, Bool.and_eq_true, Bool.and_eq_true] at h
    rw [Bool.cond_true, Bool.and_eq_true, Bool.and_eq_true]
    exact ⟨h.1, h.2.1, lastF_imp hk h.2.2⟩
  | false =>
    rw [show Nat.beq r.j (nat_lit 0) = false from h0, Bool.cond_false, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true,
      Bool.and_eq_true, Bool.and_eq_true] at h
    rw [Bool.cond_false, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true]
    exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, lastF_imp hk h.2.2.2.2.2⟩

noncomputable def pcsF (D : Dat) (A B B' k3 bn i cx qi len : Nat) (a : Nat) (l : List Pc) : Bool :=
  List.rec (motive := fun _ => Nat → Bool) (fun a => Nat.beq a (Nat.succ len))
    (fun r _ ih a => Pc.rec (fun m i' j' via l => ev (Nat.add a m) fun e => and (Nat.ble e len)
      (and (pcF D A B B' k3 bn i cx qi len a m i' j' via l) (ev (Nat.succ e) ih))) r) l a

theorem pcsF_imp {p : P} {D : Dat} (hk : 11 ≤ p.k) {i : Nat} : ∀ (l : List Pc) (a : Nat),
    pcsF D (2 * p.cn) (2 * p.q) (4 * p.q) (p.k - 3) p.bn i (D.C i) (D.Q i) (D.len i) a l = true →
    pcsB p D i a l = true
  | [], _, h => h
  | r :: l, a, h => by
    have h : (ev (a + r.m) fun e => Nat.ble e (D.len i) &&
      (pcF D (2 * p.cn) (2 * p.q) (4 * p.q) (p.k - 3) p.bn i (D.C i) (D.Q i) (D.len i) a r.m r.i r.j r.via r.l &&
        ev (e + 1) fun a => pcsF D (2 * p.cn) (2 * p.q) (4 * p.q) (p.k - 3) p.bn i (D.C i) (D.Q i) (D.len i) a l)) = true := h
    simp only [ev_eq] at h
    rw [Bool.and_eq_true, Bool.and_eq_true] at h
    show (Nat.ble (a + r.m) (D.len i) && (pcB p D i a r && force (a + r.m + 1) (fun a => pcsB p D i a l))) = true
    rw [force_eq, Bool.and_eq_true, Bool.and_eq_true]
    exact ⟨h.1, pcF_imp hk h.2.1, pcsF_imp hk l _ h.2.2⟩

/-- A certificate of a word as a number: 40 bits for each stretch or target, the number of them in the lowest 40 bits.
An entry is `t + 3 * (j + J * (i + I * z))`: for `t = 0` a target with the gap `z`, and otherwise a stretch
with `m = z`, and `via` for `t = 2`. The targets of a stretch come before it, and the stretches in reversed order. -/
noncomputable def dec (J I K : Nat) : List Pc :=
  Nat.rec (motive := fun _ => Nat → List Tg → List Pc → List Pc) (fun _ _ ps => ps)
    (fun _ ih n ts ps => ev (fldF K n) fun e => ev (Nat.succ n) fun n' =>
      ev (Nat.div e (nat_lit 3)) fun e1 => ev (Nat.mod e1 J) fun j => ev (Nat.div e1 J) fun e2 =>
      ev (Nat.mod e2 I) fun i => ev (Nat.div e2 I) fun z =>
      Nat.rec (ih n' (⟨z, i, j⟩ :: ts) ps) (fun t _ => ih n' [] (⟨z, i, j, Nat.beq t (nat_lit 1), ts⟩ :: ps))
        (Nat.mod e (nat_lit 3))) (fldF K (nat_lit 0)) (nat_lit 1) [] []

/-- `rowB`. -/
noncomputable def rowF (A B C cx V Q E a len : Nat) : Bool :=
  ev (Nat.sub len a) fun m => ev (Nat.succ m) fun m1 =>
  ev (Nat.div (Nat.sub (Nat.pow (nat_lit 2) (Nat.mul (nat_lit 40) m)) (nat_lit 1)) (nat_lit 1099511627775)) fun o =>
  ev (Nat.div (Nat.sub (Nat.pow (nat_lit 2) (Nat.mul (nat_lit 40) m1)) (nat_lit 1)) (nat_lit 1099511627775)) fun o1 =>
  ev (sliceF V a m1) fun v => ev (sliceF cx a m) fun c => ev (sliceF E a m) fun e =>
  and (bltF (nat_lit 0) a) (and (Nat.ble a len)
  (and (Nat.beq (Nat.land v (Nat.mul (nat_lit 1097364144128) o1)) (nat_lit 0))
  (and (Nat.beq (Nat.land c (Nat.mul (nat_lit 1099511627712) o)) (nat_lit 0))
  (and (leF m1 o1 (Nat.mul (nat_lit 256) v) (sliceF Q a m1))
  (and (Nat.beq (Nat.land e (Nat.mul (nat_lit 1099511627774) o)) (nat_lit 0))
  (and (leF m o (Nat.mul (nat_lit 32) e) c)
  (leF m o (Nat.add (sliceF V a m) (Nat.mul A (Nat.add c o)))
    (Nat.add (Nat.add (sliceF V (Nat.succ a) m) (Nat.mul B o)) (Nat.mul C e)))))))))
where
  /-- `leAll`. -/
  leF (_ o X Y : Nat) : Bool := and (Nat.ble X Y) (Nat.beq (Nat.land (Nat.sub Y X) (Nat.mul (nat_lit 549755813888) o)) (nat_lit 0))

theorem rowF_eq (p : P) (D : Dat) (i : Nat) :
    rowF (2 * p.cn) (2 * p.q) (2 * p.q + 64 * p.cn) (D.C i) (D.V i) (D.Q i) (D.E i) (D.st i) (D.len i) = rowB p D i := by
  unfold rowF
  simp only [ev_eq]
  rfl

/-- `wordsB`, each certificate a number. -/
noncomputable def wordsF (p : P) (D : Dat) (J I i : Nat) (ls : List Nat) : Bool :=
  ev (2 * p.cn) fun A => ev (2 * p.q) fun B => ev (4 * p.q) fun B' => ev (2 * p.q + 64 * p.cn) fun C =>
  ev (p.k - 3) fun k3 => ev p.bn fun bn =>
  List.rec (motive := fun _ => Nat → Bool) (fun _ => true) (fun K _ ih i =>
    ev (D.C i) fun cx => ev (D.Q i) fun qi => ev (D.st i) fun a => ev (D.len i) fun len =>
    and (rowF A B C cx (D.V i) qi (D.E i) a len) (and (pcsF D A B B' k3 bn i cx qi len a (dec J I K)) (ev (Nat.succ i) ih))) ls i

theorem wordsF_spec' {p : P} {D : Dat} {J I : Nat} (hk : 11 ≤ p.k) : ∀ (ls : List Nat) (a : Nat), wordsF p D J I a ls = true →
    ∀ i, a ≤ i → i < a + ls.length → ∃ l, wordB p D i l = true
  | [], a, _, i, h1, h2 => by simp at h2; omega
  | K :: ls, a, h, i, h1, h2 => by
    have h : (rowF (2 * p.cn) (2 * p.q) (2 * p.q + 64 * p.cn) (D.C a) (D.V a) (D.Q a) (D.E a) (D.st a) (D.len a) &&
      (pcsF D (2 * p.cn) (2 * p.q) (4 * p.q) (p.k - 3) p.bn a (D.C a) (D.Q a) (D.len a) (D.st a) (dec J I K) &&
        wordsF p D J I (a + 1) ls)) = true := by
      unfold wordsF at h ⊢
      simp only [ev_eq] at h ⊢
      exact h
    rw [Bool.and_eq_true, Bool.and_eq_true, rowF_eq] at h
    by_cases h3 : i = a
    · subst h3
      exact ⟨dec J I K, by unfold wordB; rw [Bool.and_eq_true]; exact ⟨h.1, pcsF_imp hk _ _ h.2.1⟩⟩
    · exact wordsF_spec' hk ls (a + 1) h.2.2 i (by omega) (by simp only [List.length_cons] at h2; omega)

theorem wordsF_spec {p : P} (hk : 11 ≤ p.k) {D : Dat} (J I : Nat) {ls : List Nat} {a b : Nat}
    (h : (Nat.beq b (a + ls.length) && wordsF p D J I a ls) = true) :
    ∀ i, a ≤ i → i < b → ∃ l, wordB p D i l = true := by
  rw [Bool.and_eq_true, beqN] at h
  intro i h1 h2
  exact wordsF_spec' hk ls a h.2 i h1 (by omega)

end SuperpermLowerBounds.Tropic.GapA
