import LowerBounds.TropicSound

/-!
# A shallow evaluator for collision witnesses

`checkWitness` walks a forbidden word piece by piece. When a kernel evaluates that walk, the
entry code of each piece stays an unevaluated term inside the next one, so the recursion depth
grows with the number of pieces. For words of about 10,000 pieces this overflows the stack of
the NanoDa checker.

`fastWitness` computes the same two entry codes, but evaluates every intermediate code to a
numeral (`force`) and splits the word in half at each level (`walkTree`), so the depth grows only
with the logarithm of the length. `checkWitness_of_fast` proves that it implies `checkWitness`.
-/

namespace SuperpermLowerBounds.Tropic

/-- `f n`, written so that a kernel reduces `n` to a numeral before it unfolds `f`. -/
noncomputable def force {α : Type} (n : Nat) (f : Nat → α) : α :=
  Nat.rec (f 0) (fun m _ => f (m + 1)) n

@[simp] theorem force_eq {α : Type} (n : Nat) (f : Nat → α) : force n f = f n := by
  cases n <;> rfl

/-- Entry code of the next piece after a piece `(d, t)` with entry code `cur`. -/
def stepPiece (k d t cur : Nat) : Nat :=
  w3Code k (S.exc k (pieceAdvance k (k - 2 - d) cur)) t

/-- Walk `m` full pieces `(0, 4)`. -/
noncomputable def walkFull (k : Nat) : Nat → Nat → Nat
  | 0, cur => cur
  | m + 1, cur => force (stepPiece k 0 4 cur) (walkFull k m)

theorem walkFull_eq (k m cur : Nat) :
    walkFull k m cur = walkWordFast k (List.replicate m (0, 4)) cur := by
  induction m generalizing cur with
  | zero => rfl
  | succ m ih => simp only [walkFull, force_eq, ih, List.replicate_succ]; rfl

/-- Walk one macro-letter. -/
noncomputable def walkLetter (k : Nat) (s : Nat × Nat × Nat) (cur : Nat) : Nat :=
  force (walkFull k s.1 cur) (stepPiece k s.2.1 s.2.2)

theorem walkLetter_eq (k : Nat) (s : Nat × Nat × Nat) (cur : Nat) :
    walkLetter k s cur = walkWordFast k (expandSym s.1 s.2.1 s.2.2) cur := by
  simp only [walkLetter, force_eq, walkFull_eq, expandSym, walkWordFast_append]; rfl

/-- Walk the macro-letters `g i, …, g (i + n - 1)`, halving the range at each level. -/
noncomputable def walkTree (k : Nat) (g : Nat → Nat × Nat × Nat) : Nat → Nat → Nat → Nat → Nat
  | 0, i, n, cur => if n = 0 then cur else walkLetter k (g i) cur
  | f + 1, i, n, cur =>
    if n = 0 then cur
    else if n = 1 then walkLetter k (g i) cur
    else force (walkTree k g f i (n / 2) cur) (walkTree k g f (i + n / 2) (n - n / 2))

/-- Number of pieces in the macro-letters `g i, …, g (i + n - 1)`. -/
noncomputable def lenTree (g : Nat → Nat × Nat × Nat) : Nat → Nat → Nat → Nat
  | 0, i, n => if n = 0 then 0 else (g i).1 + 1
  | f + 1, i, n =>
    if n = 0 then 0
    else if n = 1 then (g i).1 + 1
    else lenTree g f i (n / 2) + lenTree g f (i + n / 2) (n - n / 2)

/-- The pieces of the macro-letters `g i, …, g (i + n - 1)`. -/
def pieces (g : Nat → Nat × Nat × Nat) (i n : Nat) : List (Nat × Nat) :=
  (List.range' i n).flatMap fun j => expandSym (g j).1 (g j).2.1 (g j).2.2

theorem pieces_add (g : Nat → Nat × Nat × Nat) (i a b : Nat) :
    pieces g i (a + b) = pieces g i a ++ pieces g (i + a) b := by
  have h := List.range'_append (s := i) (m := a) (n := b) (step := 1)
  rw [Nat.one_mul] at h
  simp only [pieces, ← h, List.flatMap_append]

theorem pieces_one (g : Nat → Nat × Nat × Nat) (i : Nat) :
    pieces g i 1 = expandSym (g i).1 (g i).2.1 (g i).2.2 := by
  simp [pieces]

theorem walkTree_eq (k : Nat) (g : Nat → Nat × Nat × Nat) :
    ∀ (f i n cur : Nat), n ≤ 2 ^ f → walkTree k g f i n cur = walkWordFast k (pieces g i n) cur
  | 0, i, n, cur, h => by
    have h' : n = 0 ∨ n = 1 := by rw [Nat.pow_zero] at h; omega
    rcases h' with rfl | rfl
    · rfl
    · rw [pieces_one, ← walkLetter_eq]; rfl
  | f + 1, i, n, cur, h => by
    rw [Nat.pow_succ] at h
    unfold walkTree
    split
    · next h0 => subst h0; rfl
    split
    · next h1 => subst h1; rw [pieces_one, walkLetter_eq]
    · next h0 h1 =>
      rw [force_eq, walkTree_eq k g f i (n / 2) cur (by omega),
        walkTree_eq k g f (i + n / 2) (n - n / 2) _ (by omega),
        ← walkWordFast_append, ← pieces_add]
      congr 2; omega

theorem lenTree_eq (g : Nat → Nat × Nat × Nat) :
    ∀ (f i n : Nat), n ≤ 2 ^ f → lenTree g f i n = (pieces g i n).length
  | 0, i, n, h => by
    have h' : n = 0 ∨ n = 1 := by rw [Nat.pow_zero] at h; omega
    rcases h' with rfl | rfl
    · rfl
    · rw [pieces_one]; simp [lenTree, expandSym]
  | f + 1, i, n, h => by
    rw [Nat.pow_succ] at h
    unfold lenTree
    split
    · next h0 => subst h0; rfl
    split
    · next h1 => subst h1; rw [pieces_one]; simp [expandSym]
    · next h0 h1 =>
      rw [lenTree_eq g f i (n / 2) (by omega),
        lenTree_eq g f (i + n / 2) (n - n / 2) (by omega),
        ← List.length_append, ← pieces_add]
      congr 2; omega

/-- Shallow version of `checkWitness` for the `n` macro-letters `g 0, …, g (n - 1)`. The first
block of the witness must lie in the first letter, the second in the last letter or right after it. -/
noncomputable def fastWitness (k : Nat) (g : Nat → Nat × Nat × Nat) (n : Nat)
    (wit : Nat × Nat × Nat × Nat) : Bool :=
  let i1 := wit.1; let j1 := wit.2.1; let i2 := wit.2.2.1; let j2 := wit.2.2.2
  let a := g 0; let b := g (n - 1)
  decide (0 < n) && (decide (n - 1 ≤ 2 ^ 12) && (decide (i1 < i2) && (decide (i1 ≤ a.1) &&
  (decide (j1 < k - 1 - if i1 < a.1 then 0 else a.2.1) &&
  force (lenTree g 12 0 (n - 1)) fun L =>
    decide (L ≤ i2) &&
    force (walkFull k i1 (S.idc k)) fun e1 =>
    force (walkTree k g 12 0 (n - 1) (S.idc k)) fun e =>
    if i2 = L + b.1 + 1 then
      decide (j2 = 0) && force (walkLetter k b e) fun e2 =>
        S.canon k (pieceAdvance k j1 e1) == S.canon k (pieceAdvance k j2 e2)
    else
      decide (i2 ≤ L + b.1) && (decide (j2 < k - 1 - if i2 - L < b.1 then 0 else b.2.1) &&
        force (walkFull k (i2 - L) e) fun e2 =>
          S.canon k (pieceAdvance k j1 e1) == S.canon k (pieceAdvance k j2 e2))))))

theorem getD_letter (m d t i : Nat) (rest : List (Nat × Nat)) (hi : i ≤ m) :
    ((expandSym m d t ++ rest).getD i (0, 0)).1 = if i < m then 0 else d := by
  unfold expandSym
  split
  · next h =>
    rw [List.getD_eq_getElem?_getD, List.append_assoc, List.getElem?_append_left (by simpa using h)]
    simp [h]
  · next h =>
    have : i = m := by omega
    subst this
    rw [List.getD_eq_getElem?_getD, List.append_assoc, List.getElem?_append_right (by simp)]
    simp

theorem take_letter (m d t i : Nat) (rest : List (Nat × Nat)) (hi : i ≤ m) :
    (expandSym m d t ++ rest).take i = List.replicate i (0, 4) := by
  unfold expandSym
  rw [List.append_assoc, List.take_append_of_le_length (by simpa using hi), List.take_replicate,
    Nat.min_eq_left hi]

theorem checkWitness_of_fast {k : Nat} {g : Nat → Nat × Nat × Nat} {n : Nat}
    {wit : Nat × Nat × Nat × Nat} (h : fastWitness k g n wit = true) :
    checkWitness k (pieces g 0 n) wit = true := by
  obtain ⟨i1, j1, i2, j2⟩ := wit
  simp only [fastWitness, force_eq, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hn, hn12, h12, hi1, hj1, hL, h⟩ := h
  rw [lenTree_eq g 12 0 (n - 1) hn12] at hL h
  rw [walkTree_eq k g 12 0 (n - 1) _ hn12, walkFull_eq] at h
  have hfirst : pieces g 0 n = expandSym (g 0).1 (g 0).2.1 (g 0).2.2 ++ pieces g 1 (n - 1) := by
    rw [← pieces_one, ← pieces_add]; congr 1; omega
  have hlast : pieces g 0 n = pieces g 0 (n - 1) ++
      expandSym (g (n - 1)).1 (g (n - 1)).2.1 (g (n - 1)).2.2 := by
    have := pieces_add g 0 (n - 1) 1
    rw [Nat.zero_add, pieces_one] at this
    rw [← this]; congr 1; omega
  have hd1 : ((pieces g 0 n).getD i1 (0, 0)).1 = if i1 < (g 0).1 then 0 else (g 0).2.1 := by
    rw [hfirst]; exact getD_letter _ _ _ _ _ hi1
  have ht1 : (pieces g 0 n).take i1 = List.replicate i1 (0, 4) := by
    rw [hfirst]; exact take_letter _ _ _ _ _ hi1
  have hlen : (pieces g 0 n).length = (pieces g 0 (n - 1)).length + (g (n - 1)).1 + 1 := by
    rw [hlast]; simp [expandSym]; omega
  have hsplit : (pieces g 0 n).take i2 =
      (pieces g 0 n).take i1 ++ ((pieces g 0 n).drop i1).take (i2 - i1) := by
    rw [← List.take_add]; congr 1; omega
  have hwalk : ∀ c, walkWordFast k (((pieces g 0 n).drop i1).take (i2 - i1))
      (walkWordFast k ((pieces g 0 n).take i1) c) = walkWordFast k ((pieces g 0 n).take i2) c := by
    intro c; rw [← walkWordFast_append, ← hsplit]
  simp only [checkWitness, hwalk, hd1]
  rw [ht1]
  split at h
  · next he =>
    simp only [Bool.and_eq_true, decide_eq_true_eq, walkLetter_eq] at h
    obtain ⟨hj2, h⟩ := h
    have hall : (pieces g 0 n).take i2 = pieces g 0 n := List.take_of_length_le (by omega)
    have hnl : ¬ i2 < (pieces g 0 n).length := by omega
    have hle : i2 ≤ (pieces g 0 n).length := by omega
    rw [← walkWordFast_append, ← hlast] at h
    simp [hall, hnl, hle, h12, hj1, hj2]
    simpa [hj2] using h
  · next he =>
    simp only [Bool.and_eq_true, decide_eq_true_eq, walkFull_eq] at h
    obtain ⟨hi2, hj2, h⟩ := h
    have hlt : i2 < (pieces g 0 n).length := by omega
    have hle : i2 ≤ (pieces g 0 n).length := by omega
    have hd2 : ((pieces g 0 n).getD i2 (0, 0)).1 =
        if i2 - (pieces g 0 (n - 1)).length < (g (n - 1)).1 then 0 else (g (n - 1)).2.1 := by
      have := getD_letter (g (n - 1)).1 (g (n - 1)).2.1 (g (n - 1)).2.2
        (i2 - (pieces g 0 (n - 1)).length) [] (by omega)
      rw [List.append_nil] at this
      rw [← this, hlast, List.getD_eq_getElem?_getD, List.getElem?_append_right hL,
        List.getD_eq_getElem?_getD]
    have ht2 : (pieces g 0 n).take i2 = pieces g 0 (n - 1) ++
        List.replicate (i2 - (pieces g 0 (n - 1)).length) (0, 4) := by
      have := take_letter (g (n - 1)).1 (g (n - 1)).2.1 (g (n - 1)).2.2
        (i2 - (pieces g 0 (n - 1)).length) [] (by omega)
      rw [List.append_nil] at this
      rw [← this, hlast, List.take_append, List.take_of_length_le hL]
    rw [← walkWordFast_append, ← ht2] at h
    simp only [hd2, hlt, hle, h12, hj1, hj2, decide_true, Bool.and_self, Bool.not_true, ite_true,
      Bool.false_eq_true, ite_false]
    exact h

/-- Letters packed eight bits each. -/
noncomputable def unpack : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, x => Nat.mod x 256 :: unpack n (Nat.div x 256)

theorem unpack_eq (n x : Nat) :
    unpack n x = (List.range' 0 n).map fun i => x / 256 ^ i % 256 := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [unpack, ih, List.range'_succ, List.map_cons, Nat.zero_add,
      ← List.map_add_range' (a := 1) (s := 0) (n := n), List.map_map]
    refine congrArg₂ List.cons (by simp; rfl) (List.map_congr_left fun i _ => ?_)
    change x / 256 / 256 ^ i % 256 = x / 256 ^ (1 + i) % 256
    rw [Nat.div_div_eq_div_mul, Nat.pow_add, Nat.pow_one]

/-- `checkWitness` for a packed word, from the shallow check. -/
theorem checkWitness_of_packed {k : Nat} {symInfo : Nat → Nat × Nat × Nat} {n x : Nat}
    {wit : Nat × Nat × Nat × Nat}
    (h : fastWitness k (fun i => symInfo (x / 256 ^ i % 256)) n wit = true) :
    checkWitness k (expandWord symInfo (unpack n x)) wit = true := by
  have h' := checkWitness_of_fast h
  rw [unpack_eq, expandWord, List.flatMap_map]
  exact h'

end SuperpermLowerBounds.Tropic
