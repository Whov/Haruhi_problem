import GateRank548
import StrongGate547
namespace GateLedger548
open PriceClass525 ZeroLedger525 LedgerFit525 TileLedger526 TightLedger547 GateRank548 StrongGate547

def lastRank3 (m r : ℕ) (t : Tile) : List Tile → ℤ
  | [] => rank3 (r-1) (node m r t [t]) (score m t)
  | x::xs => lastRank3 m r x xs

theorem adjusted_edge {m r : ℕ} {x y : Tile} {ts : List Tile}
    (hm : 4≤m) (hr : 2≤r) (hx : interior m x) (hy : interior m y)
    (hc : cap m r (x::y::ts))
    (hf : (classify m y=.Z ∨ classify m y=.B) →
      4<score m x ∧ potential (classify m x)=0) :
    let nx := node m r x (x::y::ts)
    let ny := node m r y (y::ts)
    (stride m)*((1:ℤ)+rank3 (r-1) nx (score m x)) ≤
      (r:ℤ)*(score m y + potential (classify m y)-potential (classify m x)) +
        (stride m)*(rank3 (r-1) ny (score m y)) := by
  dsimp only
  let nx := node m r x (x::y::ts)
  let ny := node m r y (y::ts)
  obtain ⟨hn,hz⟩ := zero_graph (tag_score (by omega) hx) (tag_score (by omega) hy) (fun h => ⟨(by have := (hf h).1; omega), (hf h).2⟩)
  let z := score m y+potential (classify m y)-potential (classify m x)
  have hz' : z=0 → ZeroEdge nx ny := by
    intro he
    apply to_ranked
    · rw [tag_node,tag_node]
      apply hz
      exact he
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
  have hxv : valid (r-1) nx := node_valid hc
  have hyv : valid (r-1) ny := node_valid (cap_tail hc)
  have hfit : scoreFits (tag ny) (score m y) := by dsimp [ny]; rw [tag_node]; exact tag_score hm hy
  have hg : (tag ny=.Z ∨ tag ny=.B) → 4<score m x ∧ potential (tag nx)=0 := by
    dsimp [nx,ny]; rw [tag_node,tag_node]; exact hf
  have hz0 : score m y+potential (tag ny)-potential (tag nx)=0 → ZeroEdge nx ny := by
    dsimp [nx,ny]; rw [tag_node,tag_node]; exact hz'
  have hn0 : 0≤score m y+potential (tag ny)-potential (tag nx) := by
    dsimp [nx,ny]; rw [tag_node,tag_node]; exact hn
  have hpos : 0<score m y+potential (tag ny)-potential (tag nx) →
      stride m≤score m y+potential (tag ny)-potential (tag nx) := by
    dsimp [nx,ny]; rw [tag_node,tag_node]
    intro hh
    unfold stride
    split
    · omega
    · have ht := ParityLedger546.gap_two (by omega : 5≤m) hy hn
      omega
  have hq : stride m=1 ∨ stride m=2 := by unfold stride; split <;> simp
  have he := weighted_step (a:=r-1) (by omega) (stride m) hq hxv hyv hfit hg hz0 hn0 hpos
  have hr' : ((r-1:ℕ):ℤ)+1=r := by omega
  rw [hr'] at he
  dsimp [nx,ny] at he
  rw [tag_node,tag_node] at he
  exact he
theorem raw_sum (m r : ℕ) (hm : 4≤m) (hr : 2≤r) (x : Tile) (xs : List Tile)
    (hi : ∀ t∈x::xs, interior m t) (hc : cap m r (x::xs)) (hf : forbidden5 m (x::xs)) :
    stride m*((xs.length:ℤ)+rank3 (r-1) (node m r x (x::xs)) (score m x)) ≤
      (r:ℤ)*((xs.map (score m)).sum + lastPot m x xs-potential (classify m x))+
      stride m*(lastRank3 m r x xs) := by
  induction xs generalizing x with
  | nil => simp [lastRank3,lastPot]
  | cons y ys ih =>
    have h1 := adjusted_edge hm hr (hi x (by simp)) (hi y (by simp)) hc (hf [] x y ys rfl)
    have h2 := ih y (fun t ht => hi t (by simp [ht])) (cap_tail hc) (fun pre v u post he hp => hf (x::pre) v u post (by simp [he]) hp)
    dsimp only at h1
    simp only [List.length_cons,Nat.cast_add,Nat.cast_one,List.map_cons,List.sum_cons,lastPot,lastRank3]
    push_cast at h1 h2
    ring_nf at h1 h2 ⊢
    omega




theorem joint_last {m r : ℕ} (hr : 2≤r) (x : Tile) (xs : List Tile)
    (hc : cap m r (x::xs)) :
    stride m*lastRank3 m r x xs+(r:ℤ)*lastPot m x xs ≤
      stride m*((r:ℤ)-1)+2*(r:ℤ) := by
  induction xs generalizing x with
  | nil =>
    have hv := node_valid hc
    have he := tag_node m r x [x]
    simp only [lastRank3,lastPot,←he]
    generalize hN : node m r x [x] = nd at hv ⊢
    cases nd <;> simp [tag,potential,rank3,valid,stride] at * <;>
      repeat' first | omega | split
  | cons y ys ih => exact ih y (cap_tail hc)

theorem joint_first {m r : ℕ} {x : Tile} {xs : List Tile} (hm : 4≤m) (hr : 2≤r)
    (hi : interior m x) :
    0≤stride m*rank3 (r-1) (node m r x (x::xs)) (score m x)+
      (r:ℤ)*(score m x+potential (classify m x)) := by
  let n := node m r x (x::xs)
  have he : tag n=classify m x := tag_node m r x (x::xs)
  change 0≤stride m*rank3 (r-1) n (score m x)+(r:ℤ)*(score m x+potential (classify m x))
  by_cases hh : 0≤rank3 (r-1) n (score m x)
  · exact add_nonneg (mul_nonneg (by unfold stride; split <;> norm_num) hh)
      (mul_nonneg (by positivity) (first_nonneg hm hi))
  · obtain ⟨hn,hs⟩ := negative_is_H (by omega : rank3 (r-1) n (score m x)<0)
    rw [←he,hn]
    have h5 : (5:ℤ)≤score m x := by omega
    have hz0 := mul_le_mul_of_nonneg_left h5 (show (0:ℤ)≤r by positivity)
    have hz : 5*(r:ℤ)≤(r:ℤ)*score m x := by linarith only [hz0]
    unfold rank3 stride
    rw [if_pos hs]
    simp only [tag,potential,add_zero]
    split <;> linarith only [hz,show (2:ℤ)≤r by exact_mod_cast hr]

theorem ledger_bound (m r : ℕ) (hm : 4≤m) (hr : 2≤r) (x : Tile) (xs : List Tile)
    (hi : ∀ t∈x::xs, interior m t) (hc : cap m r (x::xs)) (hf : forbidden5 m (x::xs)) :
    stride m*(xs.length:ℤ) ≤ (r:ℤ)*((score m x+(xs.map (score m)).sum)+2)+stride m*((r:ℤ)-1) := by
  have H := raw_sum m r hm hr x xs hi hc hf
  have K := joint_last hr x xs hc
  have F := joint_first hm hr (hi x (by simp)) (xs:=xs)
  linarith only [H,K,F]
#print axioms ledger_bound
end GateLedger548
