import MaxRun479
namespace Aggregate480
open Spine473 Spacing468 Priced478 MaxRun479

theorem legal_mono (m M b B : Nat) (xs : List Bool)
    (hm : m ≤ M) (hb : b ≤ B) (h : legal m b xs) : legal M B xs := by
  induction xs generalizing b B with
  | nil => trivial
  | cons x xs ih =>
    cases x with
    | true => exact ih m M hm h
    | false =>
      obtain ⟨h1,h2⟩ := h
      exact ⟨by omega, ih (b-1) (B-1) (by omega) h2⟩

theorem split_loss (cs : List Pack474.C) :
    (((split cs).2 : List Rec).map loss).sum = (cs.map Pack474.loss).sum := by
  induction cs with
  | nil => rfl
  | cons x xs ih =>
    cases x <;> simp [split,Pack474.loss,loss,← ih]

theorem lengths_end (cs : List Pack474.C) (R : Nat)
    (hLead : (split cs).1 < R+1)
    (hcap : ∀ z j, (z,j) ∈ (split cs).2 → j < R+1) :
    cs.length ≤ (((priced R none (split cs).2).map Prod.snd).sum) + (2*R+1) := by
  have hlen := cover_len cs
  have hprices := (lengths R none (split cs).2).2
  generalize hx : (split cs).2 = xs at hlen hprices hcap ⊢
  induction xs using List.reverseRecOn with
  | nil => simp at hlen; omega
  | append_singleton ys y =>
    obtain ⟨z,j⟩ := y
    have hj := hcap z j (by simp)
    change cs.length = (split cs).1 + (((ys ++ [((z,j) : Rec)]).map width).sum) at hlen
    simp only [List.map_append,List.map_cons,List.map_nil,List.sum_append,List.sum_cons,List.sum_nil,Nat.add_zero] at hlen
    simp at hprices
    have hw : width ((z,j) : Rec) = j+1 := rfl
    rw [hw] at hlen
    omega

theorem on_cells (m R : Nat) (cs : List Pack474.C)
    (hR : 7≤R)
    (hLead : (split cs).1 < R+1)
    (hcap : ∀ z j, (z,j) ∈ (split cs).2 → j < R+1)
    (letLocal : Valid R none (split cs).2)
    (hExt : ((priced R none (split cs).2).map fun z => z.1.extra).sum ≤
      2*heavy ((split cs).2.map heavyDef)+1)
    (hLoss : (split cs).2.length + heavy ((split cs).2.map heavyDef) ≤
      (((split cs).2 : List Rec).map loss).sum)
    (hlegal : legal m m (flags R none (split cs).2)) :
    ((m:ℤ)+1)*cs.length ≤ (((m:ℤ)+1)*R-1)*(cs.map Pack474.loss).sum+
      ((m:ℤ)+1)*(R+7) := by
  by_cases he : (split cs).2 = []
  · have hc := cover_len cs
    have hl := split_loss cs
    simp [he] at hc hl
    rw [← hl]
    have hh : cs.length ≤ R+7 := by omega
    have hz : 0 ≤ (m:ℤ)+1 := by positivity
    simpa using mul_le_mul_of_nonneg_left (show (cs.length:ℤ) ≤ (R:ℤ)+7 by exact_mod_cast hh) hz
  · have hp := (lengths R none (split cs).2).1
    have hn : 0 < (split cs).2.length := List.length_pos_iff.mpr he
    rw [split_loss] at hLoss
    apply aggregate m R cs.length (cs.map Pack474.loss).sum
      (heavy ((split cs).2.map heavyDef)) (2*R+1) (priced R none (split cs).2)
      hR letLocal hlegal
    · omega
    · omega
    · rfl
    · have h := lengths_end cs R hLead hcap
      omega

theorem packed_budget (g m R : Nat) (cs : List Pack474.C) (N d : Nat)
    (hR : 7≤R) (hN : N≤cs.length+1) (hd : (cs.map Pack474.loss).sum≤d)
    (hgood : ∀ c ∈ cs, Pack474.good g c)
    (hLead : (split cs).1 < R+1)
    (hcap : ∀ z j, (z,j) ∈ (split cs).2 → j < R+1)
    (htight : ∀ (a b : List Rec) w v i j,
      (split cs).2 = a ++ ((w,1),i)::((v,1),j)::b → j+1 < R+1)
    (hlegal : legal m m (flags R none (split cs).2)) :
    ((m:ℤ)+1)*N ≤ (((m:ℤ)+1)*R-1)*d+((m:ℤ)+1)*(R+8) := by
  obtain ⟨h1,h2,_,_,h5⟩ := from_cells g R cs hgood hcap htight
  have hh := on_cells m R cs hR hLead hcap h1 h2 h5 hlegal
  have hT : 0 ≤ ((m:ℤ)+1)*R-1 := by nlinarith only [show (m:ℤ)*R ≥ 0 by positivity,show (R:ℤ)≥7 by exact_mod_cast hR]
  have hr := restore_last ((m:ℤ)+1) (((m:ℤ)+1)*R-1) cs.length d
    (cs.map Pack474.loss).sum (((m:ℤ)+1)*(R+7)) N
    (by positivity) hT (by exact_mod_cast hd) (by exact_mod_cast hN) hh
  linarith

#print axioms packed_budget
theorem budget5 {α : Type} (held : α) {p : List α} {raw xs : List Nat}
    {N d : Nat} (hp : p.length=16) (hn : (Join471.Trace471.rows held p raw).Nodup)
    (hraw : (Pack474.actual 5 xs ++ [0]) <:+: raw)
    (hpack : Partition467.Pack (Pack474.P 5) 5 xs N d) :
    (79:ℤ)*N ≤ 2290*d+2923 := by
  obtain ⟨cs,_,hN,hd,hgood,hrender⟩ := Pack474.completeSpine 5 (by decide) hpack
  have hf := hrender.trans hraw
  have hz := Join471.Trace471.noRepeat_of_trace held p raw hn
  obtain ⟨hLead,hcap⟩ := Caps476.cell_caps 5 (29+1) (by decide) raw
    (Literal470.pure5 hp hz (by decide : 0≤2)) cs hgood hf
  have ht := Local477.cell_adjacent 5 (29+1) (by decide) raw
    (Literal470.no_Y_overlong5 hp hz) (Join471.no_longX_after5 held hp hn) cs hgood hf
  have hl := legal_mono 70 78 70 78 _ (by decide) (by decide) (legal5 held hp hn cs hgood hf)
  exact packed_budget 5 78 29 cs N d (by decide) hN hd hgood hLead hcap ht hl
#print axioms budget5

theorem budget6 {α : Type} (held : α) {p : List α} {raw xs : List Nat}
    {N d : Nat} (hp : p.length=19) (hn : (Join471.Trace471.rows held p raw).Nodup)
    (hraw : (Pack474.actual 6 xs ++ [0]) <:+: raw)
    (hpack : Partition467.Pack (Pack474.P 6) 6 xs N d) :
    (105:ℤ)*N ≤ 1889*d+2730 := by
  obtain ⟨cs,_,hN,hd,hgood,hrender⟩ := Pack474.completeSpine 6 (by decide) hpack
  have hf := hrender.trans hraw
  have hz := Join471.Trace471.noRepeat_of_trace held p raw hn
  obtain ⟨hLead,hcap⟩ := Caps476.cell_caps 6 (18+1) (by decide) raw
    (Literal470.pure6 hp hz (by decide : 0≤2)) cs hgood hf
  have ht := Local477.cell_adjacent 6 (18+1) (by decide) raw
    (Literal470.no_Y_overlong6 hp hz) (Join471.no_longX_after6 held hp hn) cs hgood hf
  have hl := legal_mono 96 104 96 104 _ (by decide) (by decide) (legal6 held hp hn cs hgood hf)
  exact packed_budget 6 104 18 cs N d (by decide) hN hd hgood hLead hcap ht hl
#print axioms budget6

theorem score5 {α : Type} (held : α) {p : List α} {raw xs : List Nat}
    {N d L K : Nat} (hp : p.length=16) (hn : (Join471.Trace471.rows held p raw).Nodup)
    (hraw : (Pack474.actual 5 xs ++ [0]) <:+: raw)
    (hpack : Partition467.Pack (Pack474.P 5) 5 xs N d)
    (hG : K+1≤2*N+1)
    (hgap : 2*(L+K+1)+2*d≤58*(K+1)+52) :
    (2290:ℤ)*(2*4580*(L+K)-2*132741*K) ≤ 1159500280 := by
  have hg0 : (K:ℤ)+1 ≤ 2*N+1 := by exact_mod_cast hG
  have hw0 : 2*((L:ℤ)+K+1)+2*d ≤ 58*((K:ℤ)+1)+52 := by exact_mod_cast hgap
  exact Endpoint466.transfer 79 2290 58 N d L K 2923 52 4580 132741
    (by decide) (by decide) (by decide) hg0 (by decide)
    (budget5 held hp hn hraw hpack) (by linarith)
#print axioms score5

theorem score6 {α : Type} (held : α) {p : List α} {raw xs : List Nat}
    {N d L K : Nat} (hp : p.length=19) (hn : (Join471.Trace471.rows held p raw).Nodup)
    (hraw : (Pack474.actual 6 xs ++ [0]) <:+: raw)
    (hpack : Partition467.Pack (Pack474.P 6) 6 xs N d)
    (hG : K+1≤2*N+1)
    (hgap : 2*(L+K+1)+2*d≤82*(K+1)+74) :
    (1889:ℤ)*(2*3778*(L+K)-2*154793*K) ≤ 1119670748 := by
  have hg0 : (K:ℤ)+1 ≤ 2*N+1 := by exact_mod_cast hG
  have hw0 : 2*((L:ℤ)+K+1)+2*d ≤ 82*((K:ℤ)+1)+74 := by exact_mod_cast hgap
  exact Endpoint466.transfer 105 1889 82 N d L K 2730 74 3778 154793
    (by decide) (by decide) (by decide) hg0 (by decide)
    (budget6 held hp hn hraw hpack) (by linarith)
#print axioms score6

end Aggregate480
