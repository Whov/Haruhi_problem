import LedgerFit525
namespace TileLedger526
open PriceClass525 ZeroLedger525 LedgerFit525

def lead (m : ℕ) : List Tile → ℕ
  | [] => 0
  | t::ts => if t=A m then lead m ts+1 else 0

def cap (m r : ℕ) (ts : List Tile) : Prop :=
  ∀ before after, ts ≠ before ++ List.replicate r (A m) ++ after

theorem cap_tail {m r : ℕ} {t : Tile} {ts : List Tile} (h : cap m r (t::ts)) :
    cap m r ts := fun before after he => h (t::before) after (by simp [he])

theorem cap_lead {m r : ℕ} {ts : List Tile} (hc : cap m r ts) : lead m ts<r := by
  have H : ∃ ys, ts=List.replicate (lead m ts) (A m) ++ ys := by
    induction ts with
    | nil => exact ⟨[],rfl⟩
    | cons t ts ih =>
      by_cases he : t=A m
      · subst t
        obtain ⟨ys,hys⟩ := ih (cap_tail hc)
        exact ⟨ys,by simpa [lead,List.replicate_succ] using hys⟩
      · exact ⟨t::ts, by simp [lead,he]⟩
  obtain ⟨ys,hys⟩ := H
  by_contra! hh
  apply hc [] (List.replicate (lead m ts-r) (A m) ++ ys)
  conv_lhs => rw [hys]
  have e : List.replicate (lead m ts) (A m) =
      List.replicate r (A m) ++ List.replicate (lead m ts-r) (A m) := by
    rw [← List.replicate_add,show r+(lead m ts-r)=lead m ts by omega]
  rw [e,List.append_assoc,List.nil_append]

def node (m r : ℕ) (t : Tile) (ts : List Tile) : Node :=
  match classify m t with
  | .H => .H | .Z => .Z | .A => .A (r-1-lead m ts)
  | .S => .S | .C => .C | .B => .B

theorem tag_node (m r : ℕ) (t : Tile) (ts : List Tile) :
    tag (node m r t ts)=classify m t := by
  unfold node
  split <;> simp_all [tag]

theorem classify_A {m : ℕ} {t : Tile} (h : classify m t=.A) : t=A m := by
  unfold classify at h
  split_ifs at h <;> simp_all

theorem node_valid {m r : ℕ} {t : Tile} {ts : List Tile} (hc : cap m r (t::ts)) :
    valid (r-1) (node m r t (t::ts)) := by
  unfold node
  split <;> try trivial
  rename_i h
  have he := classify_A h
  have hlt := cap_lead hc
  simp only [lead,if_pos he] at hlt ⊢
  change r-1-(lead m ts+1)<r-1
  omega

def forbidden (m : ℕ) (ts : List Tile) : Prop :=
  ∀ pre x y post, ts=pre++x::y::post →
    (classify m y=.Z ∨ classify m y=.B) → 2<score m x ∧ potential (classify m x)=0

theorem forbidden_tail {m : ℕ} {t : Tile} {ts : List Tile} (h : forbidden m (t::ts)) :
    forbidden m ts := fun pre x y post he hy => h (t::pre) x y post (by simp [he]) hy

theorem adjusted_edge {m r : ℕ} {x y : Tile} {ts : List Tile}
    (hm : 4≤m) (hx : interior m x) (hy : interior m y)
    (hc : cap m r (x::y::ts))
    (hf : (classify m y=.Z ∨ classify m y=.B) →
      2<score m x ∧ potential (classify m x)=0) :
    let nx := node m r x (x::y::ts)
    let ny := node m r y (y::ts)
    (1:ℤ)+rank (r-1) nx ≤
      ((r-1+3:ℕ):ℤ)*(score m y + potential (classify m y)-potential (classify m x)) +
        rank (r-1) ny := by
  dsimp only
  let nx := node m r x (x::y::ts)
  let ny := node m r y (y::ts)
  obtain ⟨hn,hz⟩ := zero_graph (tag_score hm hx) (tag_score hm hy) hf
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
  have hE := edge_charge (node_valid hc) (node_valid (cap_tail hc)) (w:=fun _ _ => z.toNat) hz'
  have hEi : ((1+rank (r-1) nx:ℕ):ℤ) ≤
      (((r-1+3)*z.toNat+rank (r-1) ny:ℕ):ℤ) := by exact_mod_cast hE
  push_cast at hEi
  rw [Int.toNat_of_nonneg (show 0≤z from hn)] at hEi
  exact hEi

def lastRank (m r : ℕ) (t : Tile) : List Tile → ℕ
  | [] => rank (r-1) (node m r t [t])
  | x::xs => lastRank m r x xs

def lastPot (m : ℕ) (t : Tile) : List Tile → ℤ
  | [] => potential (classify m t)
  | x::xs => lastPot m x xs

theorem raw_sum (m r : ℕ) (hm : 4≤m) (x : Tile) (xs : List Tile)
    (hi : ∀ t∈x::xs, interior m t) (hc : cap m r (x::xs)) (hf : forbidden m (x::xs)) :
    (xs.length:ℤ)+rank (r-1) (node m r x (x::xs)) ≤
      ((r-1+3:ℕ):ℤ)*((xs.map (score m)).sum + lastPot m x xs-potential (classify m x))+
      lastRank m r x xs := by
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

theorem lastRank_bound {m r : ℕ} {x : Tile} {xs : List Tile} (hc : cap m r (x::xs)) :
    lastRank m r x xs≤(r-1)+2 := by
  induction xs generalizing x with
  | nil => have h := rank_le (node_valid hc); simpa [lastRank,Nat.add_comm] using h
  | cons y ys ih => exact ih (cap_tail hc)

theorem lastPot_bound (m : ℕ) (x : Tile) (xs : List Tile) : lastPot m x xs ≤ 2 := by
  induction xs generalizing x with
  | nil => unfold lastPot; cases classify m x <;> decide
  | cons y ys ih => exact ih y

theorem first_nonneg {m : ℕ} {x : Tile} (hm : 4≤m) (hi : interior m x) :
    0≤score m x+potential (classify m x) := by
  have h:=tag_score hm hi
  cases he : classify m x <;> simp [he,scoreFits,potential] at * <;> omega

theorem ledger_bound (m r : ℕ) (hm : 4≤m) (hr : 1≤r) (x : Tile) (xs : List Tile)
    (hi : ∀ t∈x::xs, interior m t) (hc : cap m r (x::xs)) (hf : forbidden m (x::xs)) :
    (xs.length:ℤ) ≤ (r+2:ℕ)*((score m x+(xs.map (score m)).sum)+2)+(r+1:ℕ) := by
  have H := raw_sum m r hm x xs hi hc hf
  have K := lastRank_bound hc
  have K' : (lastRank m r x xs:ℤ)≤(r+1:ℕ) := by exact_mod_cast (show lastRank m r x xs≤r+1 by omega)
  have zz := first_nonneg hm (hi x (by simp))
  have hz := lastPot_bound m x xs
  have hh : (xs.map (score m)).sum + lastPot m x xs-potential (classify m x)
      ≤ (score m x+(xs.map (score m)).sum)+2 := by linarith
  have hmul := mul_le_mul_of_nonneg_left hh (show (0:ℤ)≤(r+2:ℕ) by positivity)
  rw [show r-1+3=r+2 by omega] at H
  linarith [show (0:ℤ)≤rank (r-1) (node m r x (x::xs)) by positivity]
#print axioms ledger_bound
end TileLedger526
