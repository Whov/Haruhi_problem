import Join471
import Ledger465
import Spacing468

namespace Chain472
open Defect464 PeriodTable464 CropTable465 Ledger465
set_option maxRecDepth 24000
set_option maxHeartbeats 3000000

def rawDefect (g : Nat) : Defect → List Nat
  | .X => PeriodTable464.X g
  | .Y => CropTable465.Y g

def encode (g r : Nat) (ds : List Defect) : List Nat :=
  ds.flatMap fun z => gapWord g r (rawDefect g z)

theorem encode_cons (g r : Nat) (z : Defect) (zs : List Defect) :
    encode g r (z::zs) = gapWord g r (rawDefect g z) ++ encode g r zs := rfl

theorem encode_append (g r : Nat) (a b : List Defect) :
    encode g r (a++b) = encode g r a ++ encode g r b := by
  simp [encode]

theorem encode_rep (g r j : Nat) (z : Defect) :
    encode g r (List.replicate j z) = repeated (gapWord g r (rawDefect g z)) j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [List.replicate_succ,repeated_succ]
    change gapWord g r (rawDefect g z) ++ encode g r (List.replicate j z) = _
    rw [ih]

-- Every suffix of a clean chain, with the reserved row, begins at deficit zero.
theorem encode_zero (g r : Nat) (hg : 4 ≤ g) (hr : 3 ≤ r) (ds : List Defect) :
    ∃ cs, encode g r ds ++ [0] = 0::cs := by
  cases ds with
  | nil => exact ⟨[],rfl⟩
  | cons z zs =>
    unfold encode
    simp only [List.flatMap_cons]
    unfold gapWord
    have ha : 0 < g*(2*g+1)-2 := by
      have hp : g ≤ g*(2*g+1) := Nat.le_mul_of_pos_right _ (by omega)
      omega
    rw [show r-2 = (r-3)+1 by omega,repeated_succ]
    unfold E A
    rw [show g*(2*g+1)-2 = (g*(2*g+1)-3)+1 by omega,repeated_succ]
    unfold longWord
    rw [show 3*g-2 = (3*g-3)+1 by omega,List.replicate_succ]
    simp [List.cons_append]

-- If a repeated block occurs in the defect list, the next row used to
-- compare it is either the first digit of the next block or the reserve.
theorem hom_infix (g r j : Nat) (hg : 4 ≤ g) (hr : 3 ≤ r)
    (z : Defect) (ds : List Defect) (h : List.replicate j z <:+: ds) :
    (repeated (gapWord g r (rawDefect g z)) j ++ [0]) <:+:
      (encode g r ds ++ [0]) := by
  obtain ⟨a,b,hs⟩ := h
  obtain ⟨cs,hc⟩ := encode_zero g r hg hr b
  refine ⟨encode g r a,cs,?_⟩
  rw [←hs]
  simp [encode_append,encode_rep,List.append_assoc,hc]

def MixedForbidden (g r : Nat) (raw : List Nat) : Prop :=
    ¬ (rawDefect g .X ++ repeated (E g) (r-2) ++ rawDefect g .Y ++ [0]) <:+: raw

-- Every remaining maximal spacing comes with a fixed factorization,
-- so an XY pair is rejected by a single infix test.
theorem ordered_of_factor (g r : Nat) (hg : 4 ≤ g) (hr : 3 ≤ r)
    (raw : List Nat) (hm : MixedForbidden g r raw)
    (z : Defect) (ds : List Defect)
    (h : (rawDefect g z ++ encode g r ds ++ [0]) <:+: raw) :
    ordered (z::ds) := by
  cases ds with
  | nil => cases z <;> trivial
  | cons t ts =>
    by_cases hb : z = .X ∧ t = .Y
    · rcases hb with ⟨rfl,rfl⟩
      obtain ⟨cs,hc⟩ := encode_zero g r hg hr ts
      have hz :
          (rawDefect g .X ++ repeated (E g) (r-2) ++ rawDefect g .Y ++ [0]) <:+:
          (rawDefect g .X ++ encode g r (.Y::ts) ++ [0]) := by
        refine ⟨[],cs,?_⟩
        simp [encode_cons,gapWord,List.append_assoc,hc]
      exact False.elim (hm (hz.trans h))
    · have hz : (rawDefect g t ++ encode g r ts ++ [0]) <:+:
          (rawDefect g z ++ encode g r (t::ts) ++ [0]) := by
        refine ⟨rawDefect g z ++ repeated (E g) (r-2),[],?_⟩
        simp [encode_cons,gapWord,List.append_assoc]
      have ho := ordered_of_factor g r hg hr raw hm t ts (hz.trans h)
      cases z <;> cases t <;> first | exact ho | simp at hb
termination_by ds.length

theorem chain_bound (g r rx ry : Nat) (hg : 4 ≤ g) (hr : 3 ≤ r)
    (raw : List Nat) (hm : MixedForbidden g r raw)
    (hx : ¬ (repeated (gapWord g r (rawDefect g .X)) rx ++ [0]) <:+: raw)
    (hy : ¬ (repeated (gapWord g r (rawDefect g .Y)) ry ++ [0]) <:+: raw)
    (z : Defect) (ds : List Defect)
    (hc : (rawDefect g z ++ encode g r ds ++ [0]) <:+: raw) :
    ds.length < rx+ry := by
  have ho := ordered_tail (ordered_of_factor g r hg hr raw hm z ds hc)
  have hi : (encode g r ds ++ [0]) <:+: raw :=
    (show (encode g r ds ++ [0]) <:+: (rawDefect g z ++ encode g r ds ++ [0]) from
      ⟨rawDefect g z,[],by simp [List.append_assoc]⟩).trans hc
  apply ordered_run_bound ds rx ry ho
  · intro h
    exact hx ((hom_infix g r rx hg hr .X ds h).trans hi)
  · intro h
    exact hy ((hom_infix g r ry hg hr .Y ds h).trans hi)

#print axioms ordered_of_factor
#print axioms chain_bound

theorem chain4 {α : Type} (held : α) (p : List α) (raw : List Nat)
    (hp : p.length=13) (hn : (Join471.Trace471.rows held p raw).Nodup)
    (z : Defect) (ds : List Defect)
    (hc : (rawDefect 4 z ++ encode 4 15 ds ++ [0]) <:+: raw) :
    ds.length < 48 := by
  have hz := Join471.Trace471.noRepeat_of_trace held p raw hn
  exact chain_bound 4 15 36 12 (by decide) (by decide) raw
    (Literal470.no_XY_longest4 hp hz (by decide : 0≤2))
    (Literal470.seqX4 hp hz (by decide : 0≤2))
    (Literal470.seqY4 hp hz (by decide : 0≤2)) z ds hc
#print axioms chain4

theorem chain5 {α : Type} (held : α) (p : List α) (raw : List Nat)
    (hp : p.length=16) (hn : (Join471.Trace471.rows held p raw).Nodup)
    (z : Defect) (ds : List Defect)
    (hc : (rawDefect 5 z ++ encode 5 30 ds ++ [0]) <:+: raw) :
    ds.length < 70 := by
  have hz := Join471.Trace471.noRepeat_of_trace held p raw hn
  exact chain_bound 5 30 55 15 (by decide) (by decide) raw
    (Literal470.no_XY_longest5 hp hz (by decide : 0≤2))
    (Literal470.seqX5 hp hz (by decide : 0≤2))
    (Literal470.seqY5 hp hz (by decide : 0≤2)) z ds hc
#print axioms chain5

theorem chain6 {α : Type} (held : α) (p : List α) (raw : List Nat)
    (hp : p.length=19) (hn : (Join471.Trace471.rows held p raw).Nodup)
    (z : Defect) (ds : List Defect)
    (hc : (rawDefect 6 z ++ encode 6 19 ds ++ [0]) <:+: raw) :
    ds.length < 96 := by
  have hz := Join471.Trace471.noRepeat_of_trace held p raw hn
  exact chain_bound 6 19 78 18 (by decide) (by decide) raw
    (Literal470.no_XY_longest6 hp hz (by decide : 0≤2))
    (Literal470.seqX6 hp hz (by decide : 0≤2))
    (Literal470.seqY6 hp hz (by decide : 0≤2)) z ds hc
#print axioms chain6

theorem legal_of_avoids (m b : Nat) (xs : List Bool)
    (hf : ¬ List.replicate (m+1) false <:+: xs)
    (hp : ¬ List.replicate (b+1) false <+: xs) :
    Spacing468.legal m b xs := by
  induction xs generalizing b with
  | nil => trivial
  | cons x xs ih =>
    have htail : xs <:+: x::xs := ⟨[x],[],by simp⟩
    have hff : ¬ List.replicate (m+1) false <:+: xs := fun h => hf (h.trans htail)
    cases x with
    | false =>
      have hb : 0 < b := by
        by_contra! hn
        have hz : b=0 := by omega
        apply hp
        subst b
        exact ⟨xs,rfl⟩
      refine ⟨hb,ih (b-1) hff ?_⟩
      intro h
      obtain ⟨rs,hr⟩ := h
      apply hp
      refine ⟨rs,?_⟩
      rw [show b+1=((b-1)+1)+1 by omega,List.replicate_succ]
      simpa using congrArg (List.cons false) hr
    | true =>
      exact ih m hff fun h => by
        obtain ⟨tail,ht⟩ := h
        exact hff ⟨[],tail,by simpa using ht⟩

theorem legal_maximal (m : Nat) (xs : List Bool)
    (hf : ¬ List.replicate (m+1) false <:+: xs) :
    Spacing468.legal m m xs := by
  apply legal_of_avoids m m xs hf
  intro h
  obtain ⟨tail,ht⟩ := h
  exact hf ⟨[],tail,by simpa using ht⟩

#print axioms legal_maximal
end Chain472
