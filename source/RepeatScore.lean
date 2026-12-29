module

public import pairs.TwoClassification

@[expose] public section

/-!
Integer scoring of greedy chunks for K = 3m+3. One step of the walk costs
nothing only when it is the efficient pair (twoMax-1, twoThreshold-2); every
other step costs at least `eps`, once a debt of four is allowed after a short
last chain.
-/

namespace RepeatPacking
open ChainReturns

def star (m : ℕ) : Chunk := .pair (twoMax m - 1) (twoThreshold m - 2)

def lastChain : Chunk → ℕ
  | .single x => x
  | .pair _ y => y

/-- Twice the loss to the mean, minus the number of chains, as an integer. -/
def iscore (m : ℕ) : Chunk → ℤ
  | .single x => (twoMax m : ℤ) + twoThreshold m - 2 - 2 * x - 1
  | .pair x y => 2 * ((twoMax m : ℤ) + twoThreshold m - 2 - x - y) - 2

def debt (m : ℕ) (c : Chunk) : ℤ := if lastChain c ≤ m + 1 then 4 else 0

def cost (m e : ℕ) (c : Chunk) : ℤ := if c = star m then 0 else e

theorem debt_nonneg (m : ℕ) (c : Chunk) : 0 ≤ debt m c := by
  unfold debt; split <;> norm_num

/-- What the directed triple says about two neighbouring chunks. -/
def Good (m : ℕ) (x y : Chunk) : Prop :=
  ∀ b, y = .pair (twoMax m) b → m + 2 ≤ b → lastChain x ≤ m + 1

def AllGood (m : ℕ) (cs : List Chunk) : Prop :=
  ∀ pre x y post, cs = pre ++ x :: y :: post → Good m x y

theorem AllGood.tail {m : ℕ} {x : Chunk} {xs : List Chunk}
    (h : AllGood m (x :: xs)) : AllGood m xs := by
  intro pre u v post he
  exact h (x :: pre) u v post (by simp [he])

theorem sizes (m : ℕ) (hm : 4 ≤ m) :
    twoMax m = twoThreshold m + m ∧ 10 * m ≤ twoThreshold m := by
  constructor
  · unfold twoMax twoThreshold; ring
  · unfold twoThreshold; nlinarith

theorem step (m e : ℕ) (hm : 4 ≤ m) (he : e ≤ 2) (hem : e + 3 ≤ m) (x y : Chunk)
    (hy : TwoInterior m y) (hg : Good m x y) :
    cost m e y ≤ iscore m y + debt m x - debt m y := by
  obtain ⟨h1, h2⟩ := sizes m hm
  have hd := debt_nonneg m x
  cases y with
  | single v =>
    change v ≤ twoThreshold m at hy
    simp only [cost, star, reduceCtorEq, ↓reduceIte, iscore, debt, lastChain] at *
    split_ifs at * <;> omega
  | pair u v =>
    change u ≤ twoMax m ∧ twoThreshold m < u ∧ v ≤ twoThreshold m - 1 ∧
      (twoThreshold m + 2 ≤ u → v ≤ twoThreshold m - 2) at hy
    obtain ⟨a1, a2, a3, a4⟩ := hy
    by_cases hu : u = twoMax m ∧ m + 2 ≤ v
    · have hx := hg v (by rw [hu.1]) hu.2
      simp only [cost, star, Chunk.pair.injEq, iscore, debt, lastChain] at *
      split_ifs <;> omega
    · simp only [cost, star, Chunk.pair.injEq, iscore, debt, lastChain] at *
      split_ifs at * <;> omega

theorem first (m e : ℕ) (hm : 4 ≤ m) (he : e ≤ 2) (hem : e + 3 ≤ m) (y : Chunk)
    (hy : TwoInterior m y) : cost m e y - 4 ≤ iscore m y - debt m y := by
  have h := step m e hm he hem (.single 0) y hy (by
    intro b _ _; exact Nat.zero_le _)
  simp only [debt, lastChain, Nat.zero_le, ↓reduceIte] at *
  linarith

theorem walk (m e : ℕ) (hm : 4 ≤ m) (he : e ≤ 2) (hem : e + 3 ≤ m)
    (prev : Chunk) (rest : List Chunk)
    (hi : ∀ x ∈ rest, TwoInterior m x) (hg : AllGood m (prev :: rest)) :
    (rest.map (cost m e)).sum ≤ (rest.map (iscore m)).sum + debt m prev := by
  induction rest generalizing prev with
  | nil => simpa using debt_nonneg m prev
  | cons x xs ih =>
    have h₁ := step m e hm he hem prev x (hi x (by simp)) (hg [] prev x xs (by simp))
    have h₂ := ih x (fun t ht => hi t (by simp [ht])) hg.tail
    simp only [List.map_cons, List.sum_cons]
    linarith

theorem total (m e : ℕ) (hm : 4 ≤ m) (he : e ≤ 2) (hem : e + 3 ≤ m) (cs : List Chunk)
    (hi : ∀ x ∈ cs, TwoInterior m x) (hg : AllGood m cs) :
    (cs.map (cost m e)).sum ≤ (cs.map (iscore m)).sum + 4 := by
  cases cs with
  | nil => simp
  | cons x xs =>
    have h₁ := first m e hm he hem x (hi x (by simp))
    have h₂ := walk m e hm he hem x xs (fun t ht => hi t (by simp [ht])) hg
    simp only [List.map_cons, List.sum_cons]
    linarith

end RepeatPacking
