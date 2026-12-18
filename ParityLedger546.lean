import TileLedger526
namespace ParityLedger546
open PriceClass525 ZeroLedger525 LedgerFit525 TileLedger526

private theorem pot_range (t : Tag) : 0≤potential t ∧ potential t≤2 := by cases t <;> decide
private theorem pot_even (t : Tag) : potential t % 2 = 0 := by cases t <;> decide

theorem gap_two {m : ℕ} {x y : Tile} (hm : 5≤m) (hy : interior m y)
    (hn : 0≤score m y+potential (classify m y)-potential (classify m x)) :
    score m y+potential (classify m y)-potential (classify m x)=0 ∨
      2≤score m y+potential (classify m y)-potential (classify m x) := by
  cases y with
  | pair a b =>
    have h₁ := pot_even (classify m (.pair a b))
    have h₂ := pot_even (classify m x)
    simp only [score] at hn ⊢
    omega
  | single a =>
    have hr := (pot_range (classify m x)).2
    have hq := (pot_range (classify m (.single a))).1
    change a≤Q m at hy
    by_cases ha : a=Q m
    · subst a
      have he : classify m (.single (Q m)) = .S := by simp [classify,Z,A,B,S]
      rw [he]
      change score m (.single (Q m))+2-potential (classify m x)=0 ∨
        2≤score m (.single (Q m))+2-potential (classify m x)
      simp only [score,M,Nat.cast_add]
      omega
    · simp only [score,M,Nat.cast_add]
      omega

theorem adjusted_edge {m r : ℕ} {x y : Tile} {ts : List Tile}
    (hm : 5≤m) (hx : interior m x) (hy : interior m y)
    (hc : cap m r (x::y::ts))
    (hf : (classify m y=.Z ∨ classify m y=.B) →
      2<score m x ∧ potential (classify m x)=0) :
    let nx := node m r x (x::y::ts)
    let ny := node m r y (y::ts)
    2*((1:ℤ)+rank (r-1) nx) ≤
      ((r-1+3:ℕ):ℤ)*(score m y + potential (classify m y)-potential (classify m x)) +
        2*(rank (r-1) ny) := by
  dsimp only
  let nx := node m r x (x::y::ts)
  let ny := node m r y (y::ts)
  obtain ⟨hn,hz⟩ := zero_graph (tag_score (by omega) hx) (tag_score (by omega) hy) hf
  let z := score m y+potential (classify m y)-potential (classify m x)
  have hz' : z.toNat=0 → ZeroEdge nx ny := by
    intro he
    apply to_ranked
    · rw [tag_node,tag_node]
      apply hz
      have hzz := Int.toNat_of_nonneg (show 0≤z from hn)
      rw [he] at hzz
      exact hzz.symm
    · intro i j hxj hyj
      have hxc : classify m x=.A := by
        have h := congrArg tag hxj
        change tag (node m r x (x::y::ts)) = Tag.A at h
        rwa [tag_node] at h
      have hyc : classify m y=.A := by
        have h := congrArg tag hyj
        change tag (node m r y (y::ts)) = Tag.A at h
        rwa [tag_node] at h
      have hxt := classify_A hxc
      have hyt := classify_A hyc
      change node m r x (x::y::ts)=.A i at hxj
      change node m r y (y::ts)=.A j at hyj
      simp only [node,hxc,hyc,lead,if_pos hxt,if_pos hyt,Node.A.injEq] at hxj hyj
      have hlead := cap_lead hc
      simp only [lead,if_pos hxt,if_pos hyt] at hlead
      omega
  let w : Node → Node → ℕ := fun _ _ => z.toNat/2
  have hW : w nx ny=0 → ZeroEdge nx ny := by
    intro he
    apply hz'
    have hh : z=0 ∨ 2≤z := gap_two hm hy hn
    dsimp [w] at he
    omega
  have hE := edge_charge (node_valid hc) (node_valid (cap_tail hc)) hW
  have hh : ((1+rank (r-1) nx:ℕ):ℤ) ≤
      (((r-1+3)*(z.toNat/2)+rank (r-1) ny:ℕ):ℤ) := by exact_mod_cast hE
  have h2 : 2*((z.toNat/2:ℕ):ℤ)≤z := by omega
  simp only [Nat.cast_add,Nat.cast_one,Nat.cast_mul] at hh
  change 2*((1:ℤ)+rank (r-1) nx) ≤ ((r-1+3:ℕ):ℤ)*z+2*(rank (r-1) ny)
  have hh2 := mul_le_mul_of_nonneg_left h2 (show (0:ℤ)≤((r-1+3:ℕ):ℤ) by positivity)
  simp only [Nat.cast_add,Nat.cast_ofNat] at hh hh2 ⊢
  nlinarith only [hh,hh2]

theorem raw_sum (m r : ℕ) (hm : 5≤m) (x : Tile) (xs : List Tile)
    (hi : ∀ t∈x::xs, interior m t) (hc : cap m r (x::xs)) (hf : forbidden m (x::xs)) :
    2*((xs.length:ℤ)+rank (r-1) (node m r x (x::xs))) ≤
      ((r-1+3:ℕ):ℤ)*((xs.map (score m)).sum + lastPot m x xs-potential (classify m x))+
      2*(lastRank m r x xs) := by
  induction xs generalizing x with
  | nil => simp [lastRank,lastPot]
  | cons y ys ih =>
    have h1 := adjusted_edge hm (hi x (by simp)) (hi y (by simp)) hc (hf [] x y ys rfl)
    have h2 := ih y (fun t ht => hi t (by simp [ht])) (cap_tail hc) (forbidden_tail hf)
    dsimp only at h1
    simp only [List.length_cons,Nat.cast_add,Nat.cast_one,List.map_cons,List.sum_cons,lastPot,lastRank]
    push_cast at h1 h2
    ring_nf at h1 h2 ⊢
    omega


theorem joint_last {m r : ℕ} (hr : 1≤r) (x : Tile) (xs : List Tile)
    (hc : cap m r (x::xs)) :
    2*(lastRank m r x xs:ℤ)+((r+2:ℕ):ℤ)*lastPot m x xs ≤
      2*(r:ℤ)+2*((r+2:ℕ):ℤ) := by
  induction xs generalizing x with
  | nil =>
    have hv := node_valid hc
    have he := tag_node m r x [x]
    simp only [lastRank,lastPot,←he]
    generalize hN : node m r x [x] = nd at hv ⊢
    cases nd <;> simp [tag,potential,rank,valid] at * <;> omega
  | cons y ys ih => exact ih y (cap_tail hc)

theorem ledger_bound (m r : ℕ) (hm : 5≤m) (hr : 1≤r) (x : Tile) (xs : List Tile)
    (hi : ∀ t∈x::xs, interior m t) (hc : cap m r (x::xs)) (hf : forbidden m (x::xs)) :
    2*(xs.length:ℤ) ≤ (r+2:ℕ)*((score m x+(xs.map (score m)).sum)+2)+2*(r:ℤ) := by
  have H := raw_sum m r hm x xs hi hc hf
  rw [show r-1+3=r+2 by omega] at H
  have K := joint_last hr x xs hc
  have zz := first_nonneg (by omega : 4≤m) (hi x (by simp))
  have hmul := mul_nonneg (show (0:ℤ)≤((r+2:ℕ):ℤ) by positivity) zz
  have hpos : 0≤(rank (r-1) (node m r x (x::xs)):ℤ) := by positivity
  linarith only [H,K,hmul,hpos]

#print axioms gap_two
#print axioms ledger_bound
end ParityLedger546
