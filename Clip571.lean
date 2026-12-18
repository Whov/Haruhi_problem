import Density563
import Streak571
namespace Clip571
open GapProof562 Saturation571
open GapClip563 (clip tailCap tail_sum)

def clipRight (b : Nat) : Runs → Runs
  | .last k => .last (min k b)
  | .more k t r => .more k t (clipRight b r)
def capBoth (b : Nat) : Runs → Runs
  | .last k => .last (min k b)
  | .more k t r => .more (min k b) t (clipRight b r)

theorem rightPrefix (b : Nat) (r : Runs) : render (clipRight b r) <+: render r := by
  induction r with
  | last k =>
    refine ⟨E (k-min k b),?_⟩
    change E (min k b) ++ E (k-min k b)=E k
    rw [←E_add,Nat.add_sub_of_le (Nat.min_le_left ..)]
  | more k t r ih =>
    obtain ⟨z,hz⟩ := ih
    exact ⟨z,by simp [render,clipRight,List.append_assoc,←hz]⟩

theorem bothInfix (b : Nat) (r : Runs) : render (capBoth b r) <:+: render r := by
  cases r with
  | last k => exact (rightPrefix b (.last k)).isInfix
  | more k t r =>
    obtain ⟨z,hz⟩ := rightPrefix b r
    have ek : E (k-min k b) ++ E (min k b)=E k := by
      rw [←E_add,Nat.sub_add_cancel (Nat.min_le_left ..)]
    exact ⟨E (k-min k b),z,by
      change E (k-min k b) ++ (E (min k b) ++ t::render (clipRight b r)) ++ z =
        E k ++ t::render r
      rw [←List.append_assoc,ek]
      simp [←hz,List.append_assoc]⟩

theorem goodRight (b : Nat) (r : Runs) (ok : good r) : good (clipRight b r) := by
  induction r with
  | last => trivial
  | more k t r ih => exact ⟨ok.1,ih ok.2⟩

theorem goodBoth (b : Nat) (r : Runs) (ok : good r) : good (capBoth b r) := by
  cases r with
  | last => trivial
  | more k t r => exact ⟨ok.1,goodRight b r ok.2⟩

theorem rightGaps (b : Nat) (r : Runs) (cap : tailCap b (gaps r)) :
    gaps (clipRight b r)=clip b (gaps r) := by
  induction r with
  | last k => rfl
  | more k t r ih =>
    obtain ⟨xs,he⟩ := head_gaps r
    simp only [gaps,he,tailCap] at cap
    have hk : k≤b := cap.1
    have ht : tailCap b (gaps r) := by
      simpa [he] using cap.2
    simp only [clipRight,gaps,clip,ih ht,Nat.min_eq_left hk]

theorem bothGaps (b : Nat) (r : Runs) (cap : tailCap b (gaps r).tail) :
    gaps (capBoth b r)=clip b (gaps r) := by
  cases r with
  | last k => rfl
  | more k t r => simp [capBoth,gaps,clip,rightGaps b r cap]

theorem pairCaps (a b : Nat) (g : List Nat) (h : ∀ k∈g,k≤b)
    (lc : Gap560.NoDoubleHigh a g) : ∀ k∈Price570.pairs g, k≤a+b := by
  match g with
  | [] => simp [Price570.pairs]
  | [_] => simp [Price570.pairs]
  | x::y::g =>
    intro k hk
    rcases (List.mem_cons.mp hk) with rfl|hh
    · have hx := h x (by simp)
      have hy := h y (by simp)
      have he : x≤a ∨ y≤a := lc.1
      omega
    · exact pairCaps a b g (fun t ht => h t (by simp [ht]))
        (Streak571.low_tail a y _ (Streak571.low_tail a x _ lc)) k hh
termination_by g.length

theorem localPrice (D e R : Nat) (hed : e+1<D) (he : 1≤e)
    (w : List Nat) (hw : ∀ t∈w,t≤2) (old : Avoid D e w)
    (avoid : Density563.NoInteriorMax D w)
    (alt : ¬ words (e-1) (D-2) 2 1 R <:+: w) :
    2*(2*R+1)*w.length ≤ ((2*R+1)*(D+e-1)-1)*score w+(2*D+4)*(2*R+1) := by
  let r := decode w
  have hr : render r=w := render_decode w
  have goodr := good_decode w hw
  have av : Avoid D e (render r) := by rwa [hr]
  have caps := GapProof562.caps D e r goodr av
  let b := D-2
  let a := e-1
  let g := clip b (gaps r)
  have tails := Density563.allTails D r goodr caps.1 (by simpa only [hr] using avoid)
  have gg : gaps (capBoth b r)=g := bothGaps b r tails
  have cap := GapClip563.clip_mem b (gaps r)
  have lc := GapClip563.clip_low a b (gaps r) caps.2
  have pcap := pairCaps a b g cap lc
  have hab : a<b := by dsimp [a,b];omega
  have hsat : ¬ List.replicate (2*R+1) (a+b) <:+: Price570.pairs g := by
    intro h
    have hst := Streak571.saturation a b R hab g cap lc h
    rw [←gg] at hst
    have f : render (capBoth b r) <:+: w := by rw [←hr];exact bothInfix b r
    have ee : a+1=e := by dsimp [a];omega
    exact alt ((fromTiles a b D hab R (capBoth b r) hst (goodBoth b r goodr)
      (by rw [ee];exact avoid_factor av (bothInfix b r))).trans f)
  have hc : Price570.HasCap (a+b) (2*R+1) 0 (Price570.pairs g) :=
    Price570.cap_of_no_streak _ _ _ _ (by omega) pcap (by simpa using hsat)
  have tall := tally r
  have scoreEq : score w=num r := by rw [←hr];exact score_render r goodr
  have n : g.length=score w+1 := by rw [scoreEq];exact (GapClip563.clip_len b _).trans tall.1
  have sum : (gaps r).sum≤g.sum+2 := by
    obtain ⟨ks,hk⟩ := head_gaps r
    have hb := caps.1 (head r) (by simp [hk])
    unfold g
    rw [hk]
    have hp := tail_sum b ks (by simpa [hk] using tails)
    simp only [List.sum_cons,clip]
    dsimp [b] at *
    omega
  have m : w.length≤g.sum+score w+2 := by rw [←hr,tall.2,show score (render r)=num r from score_render r goodr];omega
  have H := Price570.packed_gap_price (a+b) (2*R+1) b w.length (score w) g []
    (Price570.pairs g) [] (by omega) (by omega) n m (by simp) (by simp) cap pcap hc
  have tar : a+b+2=D+e-1 := by dsimp [a,b];omega
  have endp : 2*b+8=2*D+4 := by dsimp [b];omega
  simpa only [tar,endp] using H

#print axioms localPrice
end Clip571
