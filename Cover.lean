import Dead

/-! A faster way to evaluate `covM`: every list is written out before it is used again. -/
namespace N7
set_option exponentiation.threshold 40000
set_option linter.deprecated false

noncomputable section
/-- the paths that go on with lane `i`, without that lane -/
def pick' (i : Nat) (L : List (List Nat × Nat)) : (List (List Nat × Nat) → Bool) → Bool :=
  @List.rec (List Nat × Nat) (fun _ => (List (List Nat × Nat) → Bool) → Bool) (fun k => k [])
    (fun l _ r k => @Prod.rec (List Nat) Nat (fun _ => Bool) (fun p m => @List.rec Nat (fun _ => Bool) (r k)
      (fun j t _ => @Bool.rec (fun _ => Bool) (r k) (r fun s => k ((t,m) :: s)) (Nat.beq i j)) p) l) L
def markR (L : List (List Nat × Nat)) : Nat :=
  @List.rec (List Nat × Nat) (fun _ => Nat) 0 (fun l _ r => @Prod.rec (List Nat) Nat (fun _ => Nat) (fun p m => @List.rec Nat (fun _ => Nat) (Nat.lor m r) (fun _ _ _ => r) p) l) L
def covR (b T : Nat) (n : Nat) : List (List Nat × Nat) → Nat → Nat → Nat → Bool :=
  @Nat.rec (fun _ => List (List Nat × Nat) → Nat → Nat → Nat → Bool) (fun _ _ _ _ => false)
    (fun _ r L U u y => ev (markR L) fun M => and (or (Nat.ble (Nat.succ u) T) (Nat.testBit M 30))
      (all (fun i => or (Nat.testBit M i) (ev (Nat.div i 6) fun k => ev (Nat.mod i 6) fun e => ev (Nat.mul b (Nat.sub 5 e)) fun c => or (Nat.ble (Nat.add u 50) c)
        (ev (NF.sc y k) fun x => ev (mk (NF.bl x) e) fun m =>
          or (Nat.beq (Nat.land U m) 0 |>.not)
            (pick' i L fun L => ev (Nat.add U m) fun U => ev (Nat.sub (Nat.add u 50) c) fun u => ev (NF.ls x e) fun y => r L U u y)))) 30)) n
def covF (b T n : Nat) (L : List (List Nat × Nat)) : Bool :=
  ev (mk (NF.bl 0) 5) fun U => ev (NF.ls 0 5) fun y => covR b T n L U 50 y
end

theorem markR_eq (L : List (List Nat × Nat)) : markR L = marks L := by
  induction L with
  | nil => rfl
  | cons l L ih =>
    obtain ⟨p,m⟩ := l
    cases p with
    | nil => change Nat.lor m (markR L) = Nat.lor m (marks L); rw [ih]
    | cons j t => exact ih

theorem pick'_eq (i : Nat) (L : List (List Nat × Nat)) (k : List (List Nat × Nat) → Bool) : pick' i L k = k (pickM i L) := by
  induction L generalizing k with
  | nil => rfl
  | cons l L ih =>
    obtain ⟨p,m⟩ := l
    cases p with
    | nil => exact ih k
    | cons j t =>
      change @Bool.rec (fun _ => Bool) (pick' i L k) (pick' i L fun s => k ((t,m) :: s)) (Nat.beq i j) = _
      unfold pickM
      cases e : Nat.beq i j with
      | false =>
        rw [List.filterMap_cons_none (by simp [e])]
        exact ih k
      | true =>
        rw [List.filterMap_cons_some (b := (t,m)) (by simp [e])]
        exact ih _

theorem swap3 (a b c : Bool) : or a (or b c) = or b (or a c) := by cases a <;> cases b <;> rfl

theorem swap4 (m a b c : Bool) : or m (or a (or b c)) = or m (or b (or a c)) := by cases m <;> cases a <;> cases b <;> rfl

theorem covR_succ (b T n : Nat) (L : List (List Nat × Nat)) (U u y : Nat) : covR b T (n+1) L U u y =
    ev (markR L) fun M => and (or (Nat.ble (Nat.succ u) T) (Nat.testBit M 30))
      (all (fun i => or (Nat.testBit M i) (ev (Nat.div i 6) fun k => ev (Nat.mod i 6) fun e => ev (Nat.mul b (Nat.sub 5 e)) fun c => or (Nat.ble (Nat.add u 50) c)
        (ev (NF.sc y k) fun x => ev (mk (NF.bl x) e) fun m =>
          or (Nat.beq (Nat.land U m) 0 |>.not)
            (pick' i L fun L => ev (Nat.add U m) fun U => ev (Nat.sub (Nat.add u 50) c) fun u => ev (NF.ls x e) fun y => covR b T n L U u y)))) 30) := rfl

theorem covR_eq (b T n : Nat) (L : List (List Nat × Nat)) (U u y : Nat) : covR b T n L U u y = covM b T n L U u y := by
  induction n generalizing L U u y with
  | zero => rfl
  | succ n ih =>
    rw [covR_succ, ev_eq, markR_eq]
    unfold covM
    congr 2
    funext i
    simp only [ev_eq]
    rw [pick'_eq, swap4]
    simp only [ih]

theorem covF_ok {b T n : Nat} {L : List (List Nat × Nat)} (h : covF b T n L = true) : covT b T n L = true := by
  unfold covF at h
  unfold covT
  simp only [ev_eq, covR_eq] at h ⊢
  exact h
end N7
