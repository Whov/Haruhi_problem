import ParityLedger546
namespace TightLedger547
open PriceClass525 ZeroLedger525 LedgerFit525 TileLedger526

def stride (m : ℕ) : ℤ := if m=4 then 1 else 2

theorem high_pot {a : ℕ} {n : Node} (hv : valid a n) (h : a+1<rank a n) :
    potential (tag n)=0 := by
  cases n <;> simp [valid,rank,tag,potential] at * <;> omega

theorem low_total {a : ℕ} {n : Node} {v : ℤ} (h : rank a n=0) (hs : scoreFits (tag n) v) :
    3≤v+potential (tag n) := by
  cases n <;> simp [rank,tag,scoreFits,potential] at * <;> omega

theorem adjusted_edge {m r : ℕ} {x y : Tile} {ts : List Tile}
    (hm : 4≤m) (hx : interior m x) (hy : interior m y)
    (hc : cap m r (x::y::ts))
    (hf : (classify m y=.Z ∨ classify m y=.B) →
      2<score m x ∧ potential (classify m x)=0) :
    let nx := node m r x (x::y::ts)
    let ny := node m r y (y::ts)
    (stride m)*((1:ℤ)+rank (r-1) nx) ≤
      ((r-1+2:ℕ):ℤ)*(score m y + potential (classify m y)-potential (classify m x)) +
        (stride m)*(rank (r-1) ny) := by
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
  have hxn := node_valid hc
  have hyn := node_valid (cap_tail hc)
  have hx' : rank (r-1) nx≤2+(r-1) := rank_le hxn
  have hi : 0≤z := hn
  by_cases h0 : z=0
  · have hlt := rank_lt (hz' (by omega)) hxn hyn
    have hle : (1:ℤ)+rank (r-1) nx ≤ rank (r-1) ny := by
      exact_mod_cast (show 1+rank (r-1) nx≤rank (r-1) ny by omega)
    rw [show score m y+potential (classify m y)-potential (classify m x)=z from rfl,h0]
    simp only [mul_zero,zero_add]
    exact mul_le_mul_of_nonneg_left hle (by unfold stride; split <;> norm_num)
  have hboundN : rank (r-1) nx≤(r-1)+2 := by omega
  have hbound : (rank (r-1) nx:ℤ)≤((r-1:ℕ):ℤ)+2 := by exact_mod_cast hboundN
  have hrare : z<3 → 1+rank (r-1) nx ≤ (r-1)+2+rank (r-1) ny := by
    intro hzlt
    by_contra! hno
    have noh : (r-1)+1 < rank (r-1) nx := by omega
    have nol : rank (r-1) ny=0 := by omega
    have hp := high_pot hxn noh
    have hys : scoreFits (tag ny) (score m y) := by
      dsimp [ny]; rw [tag_node]; exact tag_score hm hy
    have hz' := low_total nol hys
    dsimp only [nx,ny] at hp hz'
    rw [tag_node] at hp hz'
    dsimp [z] at hzlt
    omega
  change stride m*(1+(rank (r-1) nx:ℤ)) ≤ ((r-1+2:ℕ):ℤ)*z+stride m*rank (r-1) ny
  by_cases h3 : 3≤z
  · have hc := mul_le_mul_of_nonneg_left h3 (show 0≤((r-1+2:ℕ):ℤ) by positivity)
    simp only [Nat.cast_add,Nat.cast_ofNat] at hc ⊢
    unfold stride
    split <;> nlinarith only [hc,hbound,show (0:ℤ)≤rank (r-1) ny by positivity,
      show (0:ℤ)≤((r-1:ℕ):ℤ) by positivity]
  · have hle := hrare (by omega)
    have hh : 1+(rank (r-1) nx:ℤ) ≤ ((r-1+2:ℕ):ℤ)+(rank (r-1) ny:ℤ) := by
      exact_mod_cast hle
    have hcz : stride m≤z := by
      unfold stride
      split
      · omega
      · have hg : 5≤m := by omega
        have hv : z=0 ∨ 2≤z := ParityLedger546.gap_two hg hy hn
        omega
    have hcmp := mul_le_mul_of_nonneg_left hcz (show 0≤((r-1+2:ℕ):ℤ) by positivity)
    by_cases hm4 : m=4 <;> simp [stride,hm4] at hcmp ⊢ <;> push_cast at hh <;> linarith only [hh,hcmp]


theorem raw_sum (m r : ℕ) (hm : 4≤m) (x : Tile) (xs : List Tile)
    (hi : ∀ t∈x::xs, interior m t) (hc : cap m r (x::xs)) (hf : forbidden m (x::xs)) :
    stride m*((xs.length:ℤ)+rank (r-1) (node m r x (x::xs))) ≤
      ((r-1+2:ℕ):ℤ)*((xs.map (score m)).sum + lastPot m x xs-potential (classify m x))+
      stride m*(lastRank m r x xs) := by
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
    stride m*(lastRank m r x xs:ℤ)+((r+1:ℕ):ℤ)*lastPot m x xs ≤
      stride m*(r:ℤ)+2*((r+1:ℕ):ℤ) := by
  induction xs generalizing x with
  | nil =>
    have hv := node_valid hc
    have he := tag_node m r x [x]
    simp only [lastRank,lastPot,←he]
    generalize hN : node m r x [x] = nd at hv ⊢
    cases nd <;> simp [tag,potential,rank,valid,stride] at * <;> split <;> omega
  | cons y ys ih => exact ih y (cap_tail hc)

theorem joint_first {m r : ℕ} {x : Tile} {xs : List Tile} (hm : 4≤m) (hr : 1≤r)
    (hi : interior m x) :
    stride m*(rank (r-1) (node m r x (x::xs)):ℤ)+
      ((r+1:ℕ):ℤ)*(score m x+potential (classify m x)) ≥ stride m := by
  let n := node m r x (x::xs)
  have he : tag n = classify m x := tag_node m r x (x::xs)
  have hh := tag_score hm hi
  rw [←he] at hh ⊢
  change stride m*(rank (r-1) n:ℤ)+((r+1:ℕ):ℤ)*(score m x+potential (tag n)) ≥ stride m
  by_cases h : rank (r-1) n=0
  · have hh' := low_total h hh
    have hm' := mul_le_mul_of_nonneg_left hh' (show (0:ℤ)≤((r+1:ℕ):ℤ) by positivity)
    simp only [h,Nat.cast_zero,mul_zero,zero_add]
    unfold stride
    split <;> push_cast at hm' ⊢ <;> linarith only [hm',show (1:ℤ)≤r by exact_mod_cast hr]
  · have hpos := first_nonneg hm hi
    rw [←he] at hpos
    have hh' : (1:ℤ)≤rank (r-1) n := by exact_mod_cast (show 1≤rank (r-1) n by omega)
    have hp := mul_nonneg (show (0:ℤ)≤((r+1:ℕ):ℤ) by positivity) hpos
    unfold stride
    split <;> linarith

theorem ledger_bound (m r : ℕ) (hm : 4≤m) (hr : 1≤r) (x : Tile) (xs : List Tile)
    (hi : ∀ t∈x::xs, interior m t) (hc : cap m r (x::xs)) (hf : forbidden m (x::xs)) :
    stride m*(xs.length:ℤ) ≤ (r+1:ℕ)*((score m x+(xs.map (score m)).sum)+2)+stride m*((r:ℤ)-1) := by
  have H := raw_sum m r hm x xs hi hc hf
  rw [show r-1+2=r+1 by omega] at H
  have K := joint_last hr x xs hc
  have F := joint_first hm hr (hi x (by simp)) (xs:=xs)
  linarith only [H,K,F]

#print axioms ledger_bound
end TightLedger547
