import Window509
namespace LocalRates510
open Window482 Grammar483 Cuts484 Window509
open Escape460 (price)
def RatesLocal (s : Tariff) : Prop :=
  0 < s.T ∧ 0 ≤ s.q ∧ 0 ≤ s.run ∧ 0 ≤ s.partial ∧ 0 ≤ s.extra ∧
    (∀ short extra, s.run+s.toll short extra ≤ 0)

theorem local_of_old {s : Tariff} (h : Rates s) : RatesLocal s :=
  ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2.1⟩

theorem tail_cap_local {s w} (hs : RatesLocal s) (h : Terminal s w) :
    w.sum ≤ s.run+3*s.partial := by
  obtain ⟨r,t,rfl,hr,hlen,ht⟩ := h
  rw [List.sum_append]
  have h' := sum_bound t s.partial ht
  have h3 := mul_le_mul_of_nonneg_right
    (show (t.length:ℤ) ≤ 3 by exact_mod_cast hlen) hs.2.2.2.1
  linarith

theorem partial_token_local (s : Tariff) (m d : Int)
    (hs : RatesLocal s) (hm : m ≤ s.n-3) (hd : 0 ≤ d)
    (hc : s.c ≤ s.q*(s.n-3)) :
    s.T*(2*s.q*(m+1)-(s.q*(s.n-3)-s.c)*d) ≤ s.partial := by
  have h1 := mul_le_mul_of_nonneg_left (show m+1 ≤ s.n-2 by omega)
    (show 0 ≤ 2*s.q by have := hs.2.1; omega)
  have h2 := mul_nonneg (sub_nonneg.mpr hc) hd
  apply mul_le_mul_of_nonneg_left _ (le_of_lt hs.1)
  omega

theorem short_price_local {s x} (hs : RatesLocal s) (h : Short s x) :
    x.score s ≤ s.toll true false := by
  rcases h with ⟨hd,_,hm⟩
  apply mul_le_mul_of_nonneg_left _ (le_of_lt hs.1)
  -- The outer multiplier is common to both sides.
  unfold price
  rw [hd]
  have hq := hs.2.1
  nlinarith [mul_nonneg hq (show 0 ≤ s.n-6-x.m by omega)]

theorem ordinary_price_local {s xs} (hs : RatesLocal s) (ss : Small s) (h : Ordinary s xs) :
    (xs.map (Token.score s)).sum ≤ s.T*(5*s.c-s.q*(s.n-7)) := by
  obtain ⟨hn,hc,hA⟩ := ss
  have hq := hs.2.1
  have hT := le_of_lt hs.1
  cases h with
  | one x hm hd | medium x hm hd =>
    simp [Token.score,hm,hd]
    apply mul_le_mul_of_nonneg_left _ hT
    unfold price
    nlinarith [mul_nonneg hq (show 0 ≤ s.n-5 by omega)]
  | heavy x hm hd =>
    simp [Token.score]
    apply mul_le_mul_of_nonneg_left _ hT
    unfold price
    nlinarith [mul_nonneg hq (show 0 ≤ s.n-3-x.m by omega),
      mul_nonneg (sub_nonneg.mpr hA) (show 0 ≤ x.d-3 by omega)]
  | afterZero x y hd hy h =>
    simp [Token.score,hd,hy,← mul_add]
    apply mul_le_mul_of_nonneg_left _ hT
    exact Deficit462.other_price s.n s.q s.c hq hc hn hA (.zeroThen x.m y.d) h (by intro he; cases he)
  | afterOne x y hd hy hm h =>
    simp [Token.score,hd,hy,← mul_add]
    apply mul_le_mul_of_nonneg_left _ hT
    exact Deficit462.other_price s.n s.q s.c hq hc hn hA (.oneThen x.m y.d) ⟨hm,h⟩ (by intro he; cases he)
  | afterMedium x y hd hm hy h h' =>
    simp [Token.score,hd,hy,← mul_add]
    exact mul_le_mul_of_nonneg_left (CompleteEscape461.medium_exit _ _ _ _ hq hc (by omega) hm _ h h') hT
  | afterMediumHeavy x y hd hm hy h =>
    simp [Token.score,hd,← mul_add]
    exact mul_le_mul_of_nonneg_left (CompleteEscape461.high_exit _ _ _ _ _ _ hq hc hm hy h hA) hT
  | afterMediumZero x y z hd hm hy h hz h' =>
    simp [Token.score,hd,hy,h,hz,← mul_add]
    rw [← add_assoc]
    exact mul_le_mul_of_nonneg_left (CompleteEscape461.zero_exit _ _ _ _ _ hq hc (by omega) hm h' hA) hT

theorem payment_price_local {s xs} (hs : RatesLocal s) (ss : Small s) (hp : Payment s xs) :
    ∃ sh ex, (xs.map (Token.score s)).sum ≤ s.toll sh ex := by
  cases hp with
  | short x h => exact ⟨true,false,by simpa using short_price_local hs h⟩
  | other xs h => exact ⟨false,false,by simpa [Tariff.toll] using ordinary_price_local hs ss h⟩
  | otherPlus xs x h hx =>
    refine ⟨false,true,?_⟩
    simp [Tariff.toll,overfull hx, List.sum_append]
    exact ordinary_price_local hs ss h

-- Only real cut points are needed. Suffixes inside a payment need not
-- themselves start with a valid payment.
theorem partition_score_local {s xs} (hs : RatesLocal s) (ss : Small s)
    (h : Partition s xs) : (xs.map (Token.score s)).sum ≤ s.run+3*s.partial := by
  induction h with
  | terminal run tail hr hl hv =>
    apply tail_cap_local hs
    refine ⟨run.map (Token.score s), tail.map (Token.score s),by simp,hr,by simpa,?_⟩
    intro p hp
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hp
    obtain ⟨hm,hd⟩ := hv x hx
    exact partial_token_local s x.m x.d hs hm hd ss.2.2
  | step run pay rest hr hp _ ih =>
    obtain ⟨sh,ex,hp⟩ := payment_price_local hs ss hp
    have h := hs.2.2.2.2.2 sh ex
    simp only [List.map_append,List.sum_append]
    omega

theorem normalized_window_local {s rest} {b : ℤ} (hs : RatesLocal s) (ss : Small s)
    (hf : Fits s b) (h : Partition s rest) (first : List Token)
    (hfirst : (first.map (Token.score s)).sum ≤ s.extra) :
    2*s.q*steps (first++rest) + 2*s.q*(s.n-4) -
      (s.q*(s.n-3)-s.c)*deficits (first++rest) ≤ s.q*b := by
  have h1 := partition_score_local hs ss h
  have hz : (List.map (Token.score s) (first++rest)).sum +
      s.T*(2*s.q*(s.n-4)) ≤ s.T*(s.q*b) := by
    simp only [List.map_append,List.sum_append]
    unfold Fits at hf
    omega
  rw [expand_score, ← mul_add] at hz
  apply le_of_mul_le_mul_left _ hs.1
  convert hz using 1; ring

theorem window_local {s} {b : ℤ} (hs : RatesLocal s) (ss : Small s) (he : Fits s b)
    (xs fin : List Token) (hw : Well s xs) (hc : RunCap s xs)
    (hf : fin.length ≤ 1) (hv : ∀ x ∈ fin, x.valid s) :
    2*s.q*steps (xs++fin) + 2*s.q*(s.n-4) -
      (s.q*(s.n-3)-s.c)*deficits (xs++fin) ≤ s.q*b := by
  classical
  have cap : 0 ≤ s.extra := hs.2.2.2.2.1
  cases xs with
  | nil =>
    simpa using normalized_window_local hs ss he
      (parse ss.1 [] fin hw trivial hc hf hv) [] (by simpa using cap)
  | cons x rest =>
    by_cases hx : Extra s x
    · have hnext : NoExtraHead s rest := by
        cases rest with
        | nil => trivial
        | cons y ys => exact (hw.2.1 [] x y ys rfl).1 (Or.inr (Or.inr hx))
      have hsub : rest <:+ x::rest := ⟨[x],rfl⟩
      simpa using normalized_window_local hs ss he
        (parse ss.1 rest fin (well_suffix hw hsub) hnext (runCap_suffix hc hsub) hf hv)
        [x] (by simp [overfull hx])
    · simpa using normalized_window_local hs ss he
        (parse ss.1 (x::rest) fin hw hx hc hf hv) [] (by simpa using cap)

#print axioms window_local
end LocalRates510
