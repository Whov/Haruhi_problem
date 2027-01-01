import K8.Fin

/-! A faster way to evaluate `cov`: every list is written out before it is used again. -/
namespace K8
set_option exponentiation.threshold 90000
set_option linter.deprecated false

noncomputable section
/-- the paths that go on with lane `i`, without that lane -/
def pick' (i : Nat) (L : List (List Nat)) : (List (List Nat) → Bool) → Bool :=
  @List.rec (List Nat) (fun _ => (List (List Nat) → Bool) → Bool) (fun k => k [])
    (fun l _ r k => @List.rec Nat (fun _ => Bool) (r k) (fun j t _ => @Bool.rec (fun _ => Bool) (r k) (r fun s => k (t :: s)) (Nat.beq i j)) l) L
def hasNil (L : List (List Nat)) : Bool :=
  @List.rec (List Nat) (fun _ => Bool) false (fun l _ r => @List.rec Nat (fun _ => Bool) true (fun _ _ _ => r) l) L
def covR (b T : Nat) (n : Nat) : List (List Nat) → Nat → Nat → Nat → Bool :=
  @Nat.rec (fun _ => List (List Nat) → Nat → Nat → Nat → Bool) (fun _ _ _ _ => false)
    (fun _ r L U u y => or (hasNil L) (and (Nat.ble (Nat.succ u) T)
      (all (fun i => ev (Nat.div i 7) fun k => ev (Nat.mod i 7) fun e => ev (Nat.mul b (Nat.sub 6 e)) fun c => or (Nat.ble (Nat.add u 200) c)
        (ev (NF.sc y k) fun x => ev (mk (NF.bl x) e) fun m =>
          or (Nat.beq (Nat.land U m) 0 |>.not)
            (pick' i L fun L => ev (Nat.add U m) fun U => ev (Nat.sub (Nat.add u 200) c) fun u => ev (NF.ls x e) fun y => r L U u y))) 35))) n
def covF (b T n : Nat) (L : List (List Nat)) : Bool :=
  ev (mk (NF.bl 0) 6) fun U => ev (NF.ls 0 6) fun y => covR b T n L U 200 y
end

theorem hasNil_eq (L : List (List Nat)) : hasNil L = L.any fun l => l.isEmpty := by
  induction L with
  | nil => rfl
  | cons l L ih =>
    cases l with
    | nil => rfl
    | cons j t => 
      change hasNil L = (false || L.any fun l => l.isEmpty)
      rw [ih]; rfl

theorem pick'_eq (i : Nat) (L : List (List Nat)) (k : List (List Nat) → Bool) :
    pick' i L k = k (L.filterMap fun l => match l with | [] => none | j::t => if Nat.beq i j then some t else none) := by
  induction L generalizing k with
  | nil => rfl
  | cons l L ih =>
    cases l with
    | nil => exact ih k
    | cons j t =>
      change @Bool.rec (fun _ => Bool) (pick' i L k) (pick' i L fun s => k (t :: s)) (Nat.beq i j) = _
      cases e : Nat.beq i j with
      | false =>
        rw [List.filterMap_cons_none (by simp [e])]
        exact ih k
      | true =>
        rw [List.filterMap_cons_some (b := t) (by simp [e])]
        exact ih _

theorem swap3 (a b c : Bool) : or a (or b c) = or b (or a c) := by cases a <;> cases b <;> rfl

theorem covR_succ (b T n : Nat) (L : List (List Nat)) (U u y : Nat) : covR b T (n+1) L U u y =
    or (hasNil L) (and (Nat.ble (Nat.succ u) T)
      (all (fun i => ev (Nat.div i 7) fun k => ev (Nat.mod i 7) fun e => ev (Nat.mul b (Nat.sub 6 e)) fun c => or (Nat.ble (Nat.add u 200) c)
        (ev (NF.sc y k) fun x => ev (mk (NF.bl x) e) fun m =>
          or (Nat.beq (Nat.land U m) 0 |>.not)
            (pick' i L fun L => ev (Nat.add U m) fun U => ev (Nat.sub (Nat.add u 200) c) fun u => ev (NF.ls x e) fun y => covR b T n L U u y))) 35)) := rfl

theorem covR_eq (b T n : Nat) (L : List (List Nat)) (U u y : Nat) : covR b T n L U u y = cov b T n L U u y := by
  induction n generalizing L U u y with
  | zero => rfl
  | succ n ih =>
    rw [covR_succ, hasNil_eq]
    unfold cov
    congr 3
    funext i
    simp only [ev_eq]
    rw [pick'_eq, swap3]
    simp only [ih]
    rfl

theorem covF_eq (b T n : Nat) (L : List (List Nat)) : covF b T n L = covS b T n L := by
  unfold covF covS
  simp only [ev_eq, covR_eq]
theorem covF_ok {b T n : Nat} {L : List (List Nat)} (h : covF b T n L = true) : covS b T n L = true := (covF_eq b T n L).symm.trans h
end K8
