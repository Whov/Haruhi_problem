import GapOwn

/-!
# The letters other than perfect and short sections

After such a letter only the letter itself is remembered. The potentials are given as natural
numbers (`0`: not reached, otherwise shifted by `OFF`), and every collision that is needed comes
with its place.
-/

namespace SuperpermLowerBounds.Tropic.GapA

open Hunter PreimageChain SuperpermutationBounds S ChainC
open GapEval Gap GapPack

noncomputable def walkK (k : Nat) (w : List (Nat × Nat)) (c : Nat) : Nat :=
  List.rec (motive := fun _ => Nat → Nat) (fun c => c) (fun x _ ih c => force (stepPiece k x.1 x.2 c) ih) w c

theorem walkK_eq (k : Nat) : ∀ (w : List (Nat × Nat)) (c : Nat), walkK k w c = walkWordFast k w c
  | [], _ => rfl
  | (d, t) :: w, c => by
    show force (stepPiece k d t c) (walkK k w) = _
    rw [force_eq, walkK_eq k w]; rfl

/-- A collision between block `j1` of piece `i1` of `w` and block `j2` of the piece after `w`. -/
noncomputable def clashK (k : Nat) (w : List (Nat × Nat)) (i1 j1 j2 : Nat) : Bool :=
  Nat.blt i1 w.length && (Nat.blt j1 (k - 1 - (w.getD i1 (0, 0)).1) &&
  force (walkK k (w.take i1) (S.idc k)) fun e1 => force (walkK k (w.drop i1) e1) fun e2 =>
    Nat.beq (canonK k (pieceAdvance k j1 e1)) (canonK k (pieceAdvance k j2 e2)))

theorem clashK_spec {k : Nat} {w : List (Nat × Nat)} {i1 j1 j2 dl : Nat} (h : clashK k w i1 j1 j2 = true)
    (hd : j2 < k - 1 - dl) : clash k w dl i1 j1 w.length j2 = true := by
  unfold clashK at h
  simp only [force_eq, walkK_eq, Bool.and_eq_true, Nat.blt_eq, beqN] at h
  obtain ⟨h1, h2, h3⟩ := h
  unfold clash
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, lt_irrefl, ↓reduceIte, le_refl, and_true]
  refine ⟨⟨⟨h1, h2⟩, hd⟩, ?_⟩
  simp only [canonK_eq, gpieceAdvance_eq, walk_eq, Native.idc_eq]
  rw [show (w.drop i1).take (w.length - i1) = w.drop i1 from List.take_of_length_le (by rw [List.length_drop])]
  exact h3

/-- Collision of the first block after the letters `m, d, t`. -/
structure Bs where
  m : Nat
  d : Nat
  t : Nat
  i1 : Nat
  j1 : Nat

/-- What can follow a letter: with `mx` full pieces after it, block `j2` of the next piece collides. -/
structure Lc where
  mx : Nat
  j2 : Nat
  i1 : Nat
  j1 : Nat
  bs : List Bs

section Check
variable (p : P) (N : Nat → Nat) (OFF : Nat)

/-- The potentials. -/
def potF : PotF := fun i => if N i = 0 then none else some ((N i : Int) - (OFF : Int))

def stepB (X f m d t : Nat) : Bool :=
  Nat.beq (nxF f m d) 3 || (bif isStd p.k m d t then
      Nat.ble (X + 2 * p.q * (m + 1)) (2 * p.cn + OFF + p.A * d)
    else (!(Nat.beq (N (ix p.k m d t (nxF f m d))) 0) &&
      Nat.ble (X + 2 * p.q * (m + 1)) (N (ix p.k m d t (nxF f m d)) + p.A * d)))

def endB (X f m d : Nat) : Bool :=
  !(Nat.beq (nxF f m d) 2) || Nat.ble (X + 2 * p.q * (m + 1)) (p.bn + OFF + p.A * d)

noncomputable def letterB (a : Nat × Nat × Nat) (X f : Nat) (std : Bool) (c : Lc) : Bool :=
  (Nat.ble (p.k - 2) c.mx || (Nat.blt c.j2 (p.k - 1) && clashK p.k (expandSym a.1 a.2.1 a.2.2 ++ List.replicate c.mx (0, 4)) c.i1 c.j1 c.j2)) &&
  allBelow (fun m => Nat.blt c.mx m || allBelow (fun d => (Nat.beq m c.mx && Nat.blt d (p.k - 1 - c.j2)) ||
    (allBelow (fun t => (Nat.beq d 0 && Nat.beq t 4) || ((std && isStd p.k m d t) || (stepB p N OFF X f m d t ||
        c.bs.any fun b => Nat.beq b.m m && (Nat.beq b.d d && (Nat.beq b.t t &&
          (Nat.blt 0 (p.k - 1 - (p.k - 2)) &&
            clashK p.k (expandSym a.1 a.2.1 a.2.2 ++ expandSym m d t) b.i1 b.j1 0)))))) 5 &&
      ((std && (Nat.beq d 2 && Nat.ble m (p.k - 4))) || endB p OFF X f m d))) (p.k - 1)) (p.k - 2)

end Check

variable {p : P} {N : Nat → Nat} {OFF : Nat}

theorem w_shift {m d X : Nat} {x : Int} (hX : (X : Int) = x + OFF) {Y : Nat}
    (h : X + 2 * p.q * (m + 1) ≤ Y + p.A * d) : x + w p m d ≤ (Y : Int) - OFF := by
  have h1 : ((X + 2 * p.q * (m + 1) : Nat) : Int) ≤ ((Y + p.A * d : Nat) : Int) := by exact_mod_cast h
  push_cast at h1
  unfold w
  rw [hX] at h1; linarith

theorem stepB_spec {X f m d t : Nat} {x : Int} (hX : (X : Int) = x + OFF) (h : stepB p N OFF X f m d t = true) :
    StepP p (potF N OFF) x f m d t := by
  unfold stepB at h
  rw [Bool.or_eq_true, beqN] at h
  rcases h with h | h
  · exact Or.inl h
  · refine Or.inr ?_
    cases hst : isStd p.k m d t with
    | true =>
      rw [hst, Bool.cond_true, Nat.ble_eq] at h
      have h1 := w_shift hX h
      simp only [↓reduceIte]
      push_cast at h1; linarith
    | false =>
      rw [hst, Bool.cond_false, Bool.and_eq_true, Nat.ble_eq] at h
      simp only [Bool.false_eq_true, ↓reduceIte]
      refine ⟨_, ?_, w_shift hX h.2⟩
      unfold potF
      rw [ite_eq_right]
      intro h0; rw [h0] at h; simp at h

theorem endB_spec {X f m d : Nat} {x : Int} (hX : (X : Int) = x + OFF) (h : endB p OFF X f m d = true) :
    EndP p x f m d := by
  intro hf
  unfold endB at h
  rw [hf] at h
  simp only [Nat.beq_refl, Bool.not_true, Bool.false_or, Nat.ble_eq] at h
  have h1 := w_shift hX h
  push_cast at h1; linarith

theorem letterB_spec {a : Nat × Nat × Nat} {X f : Nat} {std : Bool} {c : Lc} {x : Int}
    (hX : (X : Int) = x + OFF) (h : letterB p N OFF a X f std c = true) :
    ∀ m < p.k - 2, ∀ d < p.k - 1, AfterP p (potF N OFF) a x f std m d := by
  unfold letterB at h
  rw [Bool.and_eq_true] at h
  obtain ⟨h1, h2⟩ := h
  have wit : c.mx < p.k - 2 → ∀ d, c.j2 < p.k - 1 - d → ∃ i1 j1 j2,
      clash p.k (expandSym a.1 a.2.1 a.2.2 ++ List.replicate c.mx (0, 4)) d i1 j1
        (expandSym a.1 a.2.1 a.2.2 ++ List.replicate c.mx (0, 4)).length j2 = true := by
    intro hm d hd
    rw [Bool.or_eq_true, Nat.ble_eq, Bool.and_eq_true] at h1
    rcases h1 with h1 | h1
    · omega
    · exact ⟨_, _, _, clashK_spec h1.2 hd⟩
  intro m hm d hd
  have h3 := allBelow_spec h2 m hm
  rw [Bool.or_eq_true, Nat.blt_eq] at h3
  rcases h3 with h3 | h3
  · have hj : c.j2 < p.k - 1 := by
      rw [Bool.or_eq_true, Nat.ble_eq, Bool.and_eq_true, Nat.blt_eq] at h1
      rcases h1 with h1 | h1
      · omega
      · exact h1.1
    exact Or.inl ⟨c.mx, 0, Or.inr ⟨h3, rfl⟩, wit (by omega) 0 (by omega)⟩
  · have h4 := allBelow_spec h3 d hd
    rw [Bool.or_eq_true, Bool.and_eq_true, beqN, Nat.blt_eq] at h4
    rcases h4 with ⟨h4, h5⟩ | h4
    · exact Or.inl ⟨m, d, Or.inl ⟨rfl, rfl⟩, by rw [h4]; exact wit (by omega) d (by omega)⟩
    · rw [Bool.and_eq_true] at h4
      refine Or.inr ⟨fun t ht => ?_, ?_⟩
      · have h5 := allBelow_spec h4.1 t ht
        simp only [Bool.or_eq_true, Bool.and_eq_true, beqN] at h5
        rcases h5 with h5 | h5 | h5 | h5
        · exact Or.inl h5
        · exact Or.inr (Or.inl h5)
        · exact Or.inr (Or.inr (Or.inl (stepB_spec hX h5)))
        · rw [List.any_eq_true] at h5
          obtain ⟨b, _, h6⟩ := h5
          simp only [Bool.and_eq_true, beqN, Nat.blt_eq] at h6
          exact Or.inr (Or.inr (Or.inr ⟨_, _, clashK_spec h6.2.2.2.2 h6.2.2.2.1⟩))
      · have h5 := h4.2
        simp only [Bool.or_eq_true, Bool.and_eq_true, beqN, Nat.ble_eq] at h5
        rcases h5 with h5 | h5
        · exact Or.inl h5
        · exact Or.inr (endB_spec hX h5)

section All
variable (p N OFF)

/-- The letters with `m` full pieces that end no section. -/
noncomputable def rowLB (cs : Nat → Lc) (m : Nat) : Bool :=
  allBelow (fun d => allBelow (fun t => (Nat.beq d 0 && Nat.beq t 4) || (isStd p.k m d t ||
    allBelow (fun f => Nat.beq (N (ix p.k m d t f)) 0 ||
      letterB p N OFF (m, d, t) (N (ix p.k m d t f)) f false (cs ((m * (p.k - 1) + d) * 5 + t))) 3)) 5) (p.k - 1)

noncomputable def stdLB (cs : Nat → Lc) (m : Nat) : Bool :=
  letterB p N OFF (m, 2, 4) (p.bn + OFF) 2 true (cs ((m * (p.k - 1) + 2) * 5 + 4))

def startB : Bool :=
  allBelow (fun d => allBelow (fun t => (Nat.beq d 0 && Nat.beq t 4) ||
    stepB p N OFF (2 * p.q * (p.k - 4) + OFF) 1 0 d t) 5 && endB p OFF (2 * p.q * (p.k - 4) + OFF) 1 0 d) (p.k - 1)

end All

theorem pairFacts_of {cs : Nat → Lc} (hk : 7 ≤ p.k) (hc : p.cn ≤ p.q * (p.k - 3)) (h1 : startB p N OFF = true)
    (h2 : ∀ m < p.k - 3, stdLB p N OFF cs m = true) (h3 : ∀ m < p.k - 2, rowLB p N OFF cs m = true)
    (h4 : p.bn ≤ 6 * p.q) (h5 : p.cn ≤ p.q) : PairFacts p (potF N OFF) := by
  have hst : ((2 * p.q * (p.k - 4) + OFF : Nat) : Int) = start p + OFF := by
    unfold start
    have : ((p.k - 4 : Nat) : Int) = (p.k : Int) - 4 := by omega
    push_cast [this]; ring
  have hA : (p.A : Int) = (p.q : Int) * ((p.k : Int) - 3) - (p.cn : Int) := by
    have : ((p.k - 3 : Nat) : Int) = (p.k : Int) - 3 := by omega
    unfold P.A; rw [Nat.cast_sub hc]; push_cast [this]; ring
  refine ⟨fun d hd t ht hdt => ?_, fun d hd => ?_, fun m hm => ?_, fun m hm d hd t ht hdt hs f hf x hx => ?_, ?_, ?_, ?_⟩
  · have h6 := allBelow_spec h1 d hd
    rw [Bool.and_eq_true] at h6
    have h7 := allBelow_spec h6.1 t ht
    simp only [Bool.or_eq_true, Bool.and_eq_true, beqN] at h7
    rcases h7 with h7 | h7
    · exact absurd h7 hdt
    · exact stepB_spec hst h7
  · have h6 := allBelow_spec h1 d hd
    rw [Bool.and_eq_true] at h6
    exact endB_spec hst h6.2
  · exact letterB_spec (by push_cast; ring) (h2 m (by omega))
  · have h6 := allBelow_spec (allBelow_spec (h3 m hm) d hd) t ht
    simp only [Bool.or_eq_true, Bool.and_eq_true, beqN, hs, Bool.false_eq_true, false_or] at h6
    rcases h6 with h6 | h6
    · exact absurd h6 hdt
    · have h7 := allBelow_spec h6 f hf
      rw [Bool.or_eq_true, beqN] at h7
      unfold potF at hx
      rcases h7 with h7 | h7
      · rw [ite_eq_left h7] at hx; cases hx
      · by_cases h8 : N (ix p.k m d t f) = 0
        · rw [ite_eq_left h8] at hx; cases hx
        · rw [ite_eq_right h8] at hx
          exact letterB_spec (by have := Option.some.inj hx; linarith) h7
  · unfold w
    have : ((p.k - 4 : Nat) : Int) = (p.k : Int) - 4 := by omega
    rw [this, hA]; push_cast; ring
  · unfold w
    have : ((p.k - 7 : Nat) : Int) = (p.k : Int) - 7 := by omega
    have h6 : (p.bn : Int) ≤ 6 * p.q := by exact_mod_cast h4
    rw [this, hA]; push_cast; linarith
  · unfold w
    have : ((p.k - 5 : Nat) : Int) = (p.k : Int) - 5 := by omega
    have h6 : (p.cn : Int) ≤ p.q := by exact_mod_cast h5
    rw [this, hA]; push_cast; linarith

end SuperpermLowerBounds.Tropic.GapA
