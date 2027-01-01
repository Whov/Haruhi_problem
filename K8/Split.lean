import K8.Dead

/-! The search to the right, cut into parts: a plain search near the start that stops at states done elsewhere. -/
namespace K8
open SuperpermLowerBounds Hunter PreimageChain IntervalBound
set_option exponentiation.threshold 90000
set_option linter.deprecated false

/-- a state: used blocks, counter, sum, place -/
abbrev Stt := Nat × Nat × Nat × Nat
noncomputable section
def isin (L : List Stt) (U u z y : Nat) : Bool :=
  @List.rec Stt (fun _ => Bool) false (fun a _ r => or (and (Nat.beq a.2.2.2 y) (and (Nat.beq a.2.1 u) (and (Nat.beq a.2.2.1 z) (Nat.beq a.1 U)))) r) L
def topR (b T PR kap G : Nat) (L : List Stt) (n : Nat) : Nat → Nat → Nat → Nat → Bool :=
  @Nat.rec (fun _ => Nat → Nat → Nat → Nat → Bool) (fun _ _ _ _ => false)
    (fun _ r U u z y => or (isin L U u z y) (and (or (Nat.ble T u).not (Nat.ble z G))
      (all (fun k => ev (NF.sc y k) fun x => all (fun e => ev (Nat.mul b (Nat.sub 6 e)) fun c => or (Nat.ble (Nat.add u 200) c)
        (ev (mk (NF.bl x) e) fun m => or (Nat.beq (Nat.land U m) 0).not
          (ev (Nat.add z (ps PR (NF.bl x) e)) fun w => or (Nat.ble w kap)
            (ev (Nat.add U m) fun U => ev (Nat.sub (Nat.add u 200) c) fun u => ev (Nat.sub w kap) fun z => ev (NF.ls x e) fun y => r U u z y)))) 7) 5))) n
end

theorem isin_ok {L : List Stt} {U u z y : Nat} (h : isin L U u z y = true) : (U,u,z,y) ∈ L := by
  induction L with
  | nil => exact absurd h (by change ¬ (false = true); decide)
  | cons a t ih =>
    have h : or (and (Nat.beq a.2.2.2 y) (and (Nat.beq a.2.1 u) (and (Nat.beq a.2.2.1 z) (Nat.beq a.1 U)))) (isin t U u z y) = true := h
    rcases or_t.mp h with h|h
    · obtain ⟨h1,h⟩ := and_t.mp h
      obtain ⟨h2,h⟩ := and_t.mp h
      obtain ⟨h3,h4⟩ := and_t.mp h
      have h1 := beq_t.mp h1
      have h2 := beq_t.mp h2
      have h3 := beq_t.mp h3
      have h4 := beq_t.mp h4
      obtain ⟨a1,a2,a3,a4⟩ := a
      dsimp only at h1 h2 h3 h4
      subst h1 h2 h3 h4
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih h)

theorem topR_ok {b T PR kap G : Nat} {L : List Stt} (hL : ∀ s ∈ L, GoodW NF (ruleR PR kap G b T) ⟨s.1,s.2.1,s.2.2.1,s.2.2.2⟩) (n : Nat) :
    ∀ s : State, topR b T PR kap G L n s.used s.u s.z s.y = true → GoodW NF (ruleR PR kap G b T) s := by
  induction n with
  | zero => intro s h; exact absurd h (by change ¬ (false = true); decide)
  | succ n ih =>
    intro s h
    have h : or (isin L s.used s.u s.z s.y) (and (or (Nat.ble T s.u).not (Nat.ble s.z G))
      (all (fun k => ev (NF.sc s.y k) fun x => all (fun e => ev (Nat.mul b (Nat.sub 6 e)) fun c => or (Nat.ble (Nat.add s.u 200) c)
        (ev (mk (NF.bl x) e) fun m => or (Nat.beq (Nat.land s.used m) 0).not
          (ev (Nat.add s.z (ps PR (NF.bl x) e)) fun w => or (Nat.ble w kap)
            (ev (Nat.add s.used m) fun U => ev (Nat.sub (Nat.add s.u 200) c) fun u => ev (Nat.sub w kap) fun z => ev (NF.ls x e) fun y => topR b T PR kap G L n U u z y)))) 7) 5)) = true := h
    rcases or_t.mp h with h|h
    · exact hL _ (isin_ok h)
    obtain ⟨a,b'⟩ := and_t.mp h
    refine GoodW.mk s ?_ ?_
    · intro f
      have f : T ≤ s.u := of_decide_eq_true f
      rcases or_t.mp a with q|q
      · have := not_t.mp q; rw [ble_t.mpr f] at this; contradiction
      · exact ble_t.mp q
    · intro k hk e he al
      obtain ⟨free,big,al⟩ := al
      have al := (of_decide_eq_true al).1
      have b' := all_ok b' k hk
      rw [ev_eq] at b'
      have b' := all_ok b' e he
      simp only [ev_eq] at b'
      have b' := (or_t.mp b').resolve_left (by
        intro q
        have := ble_t.mp q
        change s.u + 200 ≤ b * (6 - e) at this
        omega)
      have b' := (or_t.mp b').resolve_left (by
        rw [show Nat.land s.used (mk (NF.bl (NF.sc s.y k)) e) = 0 from free]; decide)
      have b' := (or_t.mp b').resolve_left (by
        intro q
        have := ble_t.mp q
        change s.z + ps PR (NF.bl (NF.sc s.y k)) e ≤ kap at this
        change kap < s.z + ps PR (NF.bl (NF.sc s.y k)) e at big
        omega)
      exact ih (nextS NF (ruleR PR kap G b T) s k e) b'

/-- the right side of a certificate in parts -/
theorem Head.split {M b T q : Nat} {more : Bool} {p : List Nat} {PR kap G L U u y W z : Nat} (h : Head M b q more p PR kap G L U u y W z)
    {S : List Stt} {n : Nat} (c : topR b T PR kap G S n U u z y = true) (fit : S.all (fun s => and (Nat.ble (Nat.succ s.1) (Nat.pow 2 6732)) (and (Nat.ble (Nat.succ s.2.1) (Nat.pow 2 20)) (Nat.ble (Nat.succ s.2.2.2) 40320))) = true)
    (h0 : 0 < b) (hb : b ≤ 1000) (yes : ∀ s ∈ S, rightC b T PR kap G s.1 s.2.1 s.2.2.1 s.2.2.2 = true) : z = 0 ∨ GoodW NF (ruleR PR kap G b T) ⟨U,u,z,y⟩ := by
  right
  refine topR_ok ?_ n ⟨U,u,z,y⟩ c
  intro s hs
  have f := List.all_eq_true.mp fit s hs
  obtain ⟨f1,f⟩ := and_t.mp f
  obtain ⟨f2,f3⟩ := and_t.mp f
  exact right_good h.fair h.hk h.hG (ble_t.mp f1) (ble_t.mp f2) (ble_t.mp f3) h0 hb (yes s hs)
end K8
