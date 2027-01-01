import K8.Rules

/-! Searches cut into parts, each a separate evaluation. -/
namespace K8
open SuperpermLowerBounds Hunter PreimageChain IntervalBound
set_option linter.deprecated false

noncomputable section
/-- the state reached from `S` through the lanes in `path` -/
def goP (X : Nat → Nat) : List Nat → Nat → Nat
  | [], S => S
  | i::t, S => ev (Nat.add S (X (Nat.add (Nat.pow 2 (Nat.add 16 i)) (Nat.land S 65535)))) fun S' => goP X t S'

/-- the search below the state reached through `path`, only for the first rows marked in `m` -/
def nodeP (P : Nat → Nat → Nat) (X : Nat → Nat) (path : List Nat) (m n S : Nat) : Bool :=
  ev (goP X path S) fun S' => ev (Nat.land S' 65535) fun x => ev (Nat.land (P (Nat.pred x) S') (Nat.mul m 65536)) fun p =>
    @Nat.rec (fun _ => Bool) true (fun k _ => srch P X n x S' (Nat.succ k)) p
end

noncomputable def after (N : Net) (r : Rule) : State → List Nat → State
  | s, [] => s
  | s, i::t => after N r (nextS N r s (i/7) (i%7)) t
def Along (N : Net) (r : Rule) : State → List Nat → Prop
  | _, [] => True
  | s, i::t => i < 35 ∧ Allowed N r s (i/7) (i%7) ∧ Along N r (nextS N r s (i/7) (i%7)) t

theorem after_cat (N : Net) (r : Rule) (s : State) (p : List Nat) (i : Nat) :
    after N r s (p ++ [i]) = nextS N r (after N r s p) (i/7) (i%7) := by
  induction p generalizing s with
  | nil => rfl
  | cons a t ih => exact ih _
theorem along_cat {N : Net} {r : Rule} {s : State} {p : List Nat} {i : Nat} (h : Along N r s p) (hi : i < 35)
    (al : Allowed N r (after N r s p) (i/7) (i%7)) : Along N r s (p ++ [i]) := by
  induction p generalizing s with
  | nil => exact ⟨hi,al,trivial⟩
  | cons a t ih => exact ⟨h.1,h.2.1,ih h.2.2 al⟩

section
variable {N : Net} {r : Rule} {P : Nat → Nat → Nat} {X : Nat → Nat} (su : Abs N r P X)
include su

theorem go_ok (p : List Nat) {s : State} (h : s.Fits) (al : Along N r s p) :
    goP X p s.code = (after N r s p).code ∧ (after N r s p).Fits := by
  induction p generalizing s with
  | nil => exact ⟨rfl,h⟩
  | cons i t ih =>
    obtain ⟨hi,a,rest⟩ := al
    have c := su.crow s h (i/7) (i%7) (by omega) (by omega) a
    rw [Nat.div_add_mod] at c
    have f := su.nfits s h (i/7) (i%7) (by omega) (by omega) a
    have e : goP X (i::t) s.code = goP X t (nextS N r s (i/7) (i%7)).code := by
      rw [← c]
      change ev (s.code + X (Nat.add (2^(16+i)) (Nat.land s.code 65535))) (fun S' => goP X t S') = _
      rw [ev_eq, low16, State.code_y h]
    rw [e]
    exact ih f rest

/-- a part is right as far as it goes -/
theorem part_ok {p : List Nat} {m n : Nat} {s : State} (h : s.Fits) (al : Along N r s p)
    (yes : nodeP P X p m n s.code = true) :
    (m.testBit 35 = true → r.fl (after N r s p).u = true → (after N r s p).z ≤ r.G) ∧
    ∀ i < 35, m.testBit i = true → Allowed N r (after N r s p) (i/7) (i%7) → Good N r (after N r s (p ++ [i])) := by
  obtain ⟨g,f⟩ := go_ok su p h al
  unfold nodeP at yes
  rw [ev_eq, ev_eq, ev_eq, g, low16, State.code_y f] at yes
  set s' := after N r s p with hs
  have cat := fun i => after_cat N r s p i
  rw [← hs] at cat
  have mb : ∀ i, (Nat.mul m 65536).testBit (16+i) = m.testBit i := by
    intro i
    change (m * 2^16).testBit _ = _
    rw [Nat.mul_comm, Nat.testBit_two_pow_mul, Nat.add_sub_cancel_left]; simp
  have bits : ∀ i < 36, (Nat.land (P s'.y s'.code) (Nat.mul m 65536)).testBit (16+i) = true →
      i < 35 ∧ (Allowed N r s' (i/7) (i%7) → Good N r (nextS N r s' (i/7) (i%7))) := by
    have le : Nat.land (P s'.y s'.code) (Nat.mul m 65536) < 2^52 := lt_of_le_of_lt Nat.and_le_left (su.le s' f)
    change (@Nat.rec (fun _ => Bool) true (fun k _ => srch P X n (s'.y+1) s'.code (Nat.succ k)) (Nat.land (P s'.y s'.code) (Nat.mul m 65536))) = true at yes
    generalize Nat.land (P s'.y s'.code) (Nat.mul m 65536) = q at *
    cases q with
    | zero => intro i _ b; simp at b
    | succ q => exact srch_good su n s' f (q+1) (by omega) le yes
  have land : ∀ a i : Nat, a.testBit (16+i) = true → m.testBit i = true → (Nat.land a (Nat.mul m 65536)).testBit (16+i) = true := by
    intro a i ha hm
    change (a &&& _).testBit _ = true
    rw [Nat.testBit_and, ha, mb, hm]; rfl
  constructor
  · intro hm fl
    by_contra big
    have := (bits 35 (by decide) (land _ _ (su.top s' f fl (by omega)) hm)).1
    omega
  · intro i hi hm a
    rw [cat]
    have b := su.row s' f (i/7) (i%7) (by omega) (by omega) a
    rw [Nat.div_add_mod] at b
    exact (bits i (by omega) (land _ _ b hm)).2 a

/-- a part and the rows left out of it -/
theorem good_split {p : List Nat} {m n : Nat} {s : State} (h : s.Fits)
    (yes : nodeP P X p m n s.code = true) (kids : List Nat) (all' : all (fun i => or (Nat.testBit m i) (kids.any (Nat.beq i))) 36 = true)
    (top : Nat.testBit m 35 = true)
    (rest : ∀ i ∈ kids, Along N r s (p ++ [i]) → Good N r (after N r s (p ++ [i]))) :
    Along N r s p → Good N r (after N r s p) := by
  intro al
  obtain ⟨a,b⟩ := part_ok su h al yes
  refine Good.mk _ (a top) ?_
  intro k hk e he ok
  have e1 : (7*k+e)/7 = k := by omega
  have e2 : (7*k+e)%7 = e := by omega
  have ok' : Allowed N r (after N r s p) ((7*k+e)/7) ((7*k+e)%7) := by rw [e1, e2]; exact ok
  have goal : Good N r (after N r s (p ++ [7*k+e])) := by
    rcases or_t.mp (all_ok all' (7*k+e) (by omega)) with q|q
    · exact b _ (by omega) q ok'
    · obtain ⟨j,hj,q⟩ := List.any_eq_true.mp q
      have q := beq_t.mp q
      rw [q] at ok' ⊢
      exact rest j hj (along_cat al (by omega) ok')
  rw [after_cat, e1, e2] at goal
  exact goal

end
end K8
