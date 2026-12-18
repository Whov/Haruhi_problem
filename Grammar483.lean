import Window482
import Deficit462
namespace Grammar483
open Window482
open Escape460 (price)

structure Token where
  m : ℤ
  d : ℤ
  mode : ℕ

def Token.score (s : Tariff) (x : Token) := s.T * price s.n s.q s.c x.m x.d
def Token.valid (s : Tariff) (x : Token) := x.m ≤ s.n-3 ∧ 0 ≤ x.d
def Short (s : Tariff) (x : Token) := x.d = 2 ∧ x.mode = 4 ∧ x.m ≤ s.n-6
def Extra (s : Tariff) (x : Token) := x.d = 2 ∧ x.mode = 4 ∧ x.m = s.n-3

def Small (s : Tariff) := 14 ≤ s.n ∧ 0 ≤ s.c ∧ s.c ≤ s.q*(s.n-3)

-- Structural chunks, before attaching optional overfull successor.
inductive Ordinary (s : Tariff) : List Token → Prop
  | one (x) (hm : x.m = 0) (hd : x.d = 1) : Ordinary s [x]
  | heavy (x) (hm : x.m ≤ s.n-3) (hd : 3 ≤ x.d) : Ordinary s [x]
  | medium (x) (hm : x.m = 0) (hd : x.d = 2) : Ordinary s [x]
  | afterZero (x y) (hd : x.d = 0) (hy : y.m = 0)
      (h : (x.m = 0 ∧ 2 ≤ y.d) ∨ (x.m ≤ s.n-3 ∧ 3 ≤ y.d)) : Ordinary s [x,y]
  | afterOne (x y) (hd : x.d = 1) (hy : y.m = 0)
      (hm : x.m ≤ s.n-3) (h : 2 ≤ y.d) : Ordinary s [x,y]
  | afterMedium (x y) (hd : x.d = 2) (hm : x.m ≤ s.n-3)
      (hy : y.m = 0) (h : 1 ≤ y.d) (h' : y.d ≤ 2) : Ordinary s [x,y]
  | afterMediumHeavy (x y) (hd : x.d = 2) (hm : x.m ≤ s.n-3)
      (hy : y.m ≤ s.n-3) (h : 3 ≤ y.d) : Ordinary s [x,y]
  | afterMediumZero (x y z) (hd : x.d = 2) (hm : x.m ≤ s.n-3)
      (hy : y.m = 0) (h : y.d = 0) (hz : z.m = 0) (h' : 2 ≤ z.d) : Ordinary s [x,y,z]

theorem overfull {s x} (h : Extra s x) : x.score s = s.extra := by
  rcases h with ⟨hd,_,hm⟩
  unfold Token.score Tariff.extra price
  rw [hd, hm]
  ring

theorem short_price {s x} (hs : Rates s) (h : Short s x) :
    x.score s ≤ s.toll true false := by
  rcases h with ⟨hd,_,hm⟩
  apply mul_le_mul_of_nonneg_left _ (le_of_lt hs.1)
  -- The outer multiplier is common to both sides.
  unfold price
  rw [hd]
  have hq := hs.2.1
  nlinarith [mul_nonneg hq (show 0 ≤ s.n-6-x.m by omega)]

theorem ordinary_price {s xs} (hs : Rates s) (ss : Small s) (h : Ordinary s xs) :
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

inductive Payment (s : Tariff) : List Token → Prop
  | short (x) : Short s x → Payment s [x]
  | other (xs) : Ordinary s xs → Payment s xs
  | otherPlus (xs x) : Ordinary s xs → Extra s x → Payment s (xs++[x])

theorem payment_price {s xs} (hs : Rates s) (ss : Small s) (hp : Payment s xs) :
    ∃ sh ex, (xs.map (Token.score s)).sum ≤ s.toll sh ex := by
  cases hp with
  | short x h => exact ⟨true,false,by simpa using short_price hs h⟩
  | other xs h => exact ⟨false,false,by simpa [Tariff.toll] using ordinary_price hs ss h⟩
  | otherPlus xs x h hx =>
    refine ⟨false,true,?_⟩
    simp [Tariff.toll,overfull hx, List.sum_append]
    exact ordinary_price hs ss h

-- Only real cut points are needed. Suffixes inside a payment need not
-- themselves start with a valid payment.
inductive Partition (s : Tariff) : List Token → Prop
  | terminal (run tail) : (run.map (Token.score s)).sum ≤ s.run →
      tail.length ≤ 3 → (∀ x ∈ tail, x.valid s) → Partition s (run++tail)
  | step (run pay rest) : (run.map (Token.score s)).sum ≤ s.run →
      Payment s pay → Partition s rest → Partition s (run++pay++rest)

theorem partition_score {s xs} (hs : Rates s) (ss : Small s)
    (h : Partition s xs) : (xs.map (Token.score s)).sum ≤ s.run+3*s.partial := by
  induction h with
  | terminal run tail hr hl hv =>
    apply tail_cap hs
    refine ⟨run.map (Token.score s), tail.map (Token.score s),by simp,hr,by simpa,?_⟩
    intro p hp
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hp
    obtain ⟨hm,hd⟩ := hv x hx
    exact partial_token s x.m x.d hs hm hd ss.2.2
  | step run pay rest hr hp _ ih =>
    obtain ⟨sh,ex,hp⟩ := payment_price hs ss hp
    have h := hs.2.2.2.2.2.1 sh ex
    simp only [List.map_append,List.sum_append]
    omega

theorem full_score {s xs} (hs : Rates s) (ss : Small s)
    (h : Partition s xs) (first : Int) (hf : first ≤ s.extra) :
    first + (xs.map (Token.score s)).sum ≤ s.T*s.q*150 := by
  have h1 := partition_score hs ss h
  have h2 := hs.2.2.2.2.2.2
  omega

-- Expanded length and total deficit, including the final partial macro
-- when it is present in the token list.
def steps (xs : List Token) : ℤ := (xs.map fun x => x.m+1).sum
def deficits (xs : List Token) : ℤ := (xs.map Token.d).sum

theorem expand_score (s : Tariff) (xs : List Token) :
    (xs.map (Token.score s)).sum =
      s.T*(2*s.q*steps xs-(s.q*(s.n-3)-s.c)*deficits xs) := by
  induction xs with
  | nil => simp [steps,deficits]
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons, Token.score,price] at *
    rw [ih]
    simp only [steps,deficits,List.map_cons,List.sum_cons]
    ring

def EndpointFits (s : Tariff) :=
    s.extra+s.run+3*s.partial+s.T*(2*s.q*(s.n-4)) ≤ s.T*(s.q*150)

theorem fit17 : EndpointFits t17 := by unfold EndpointFits; decide +kernel
theorem fit20 : EndpointFits t20 := by unfold EndpointFits; decide +kernel

-- The additive correction here is from Djokovic's WStatement / Halfar's
-- window normalization. It is not an additional token.
theorem normalized_window {s rest} (hs : Rates s) (ss : Small s)
    (hf : EndpointFits s) (h : Partition s rest) (first : List Token)
    (hfirst : (first.map (Token.score s)).sum ≤ s.extra) :
    2*s.q*steps (first++rest) + 2*s.q*(s.n-4) -
      (s.q*(s.n-3)-s.c)*deficits (first++rest) ≤ s.q*150 := by
  have h1 := partition_score hs ss h
  have hz : (List.map (Token.score s) (first++rest)).sum +
      s.T*(2*s.q*(s.n-4)) ≤ s.T*(s.q*150) := by
    simp only [List.map_append,List.sum_append]
    unfold EndpointFits at hf
    omega
  rw [expand_score, ← mul_add] at hz
  apply le_of_mul_le_mul_left _ hs.1
  convert hz using 1; ring

#print axioms expand_score
#print axioms normalized_window
#print axioms fit17
#print axioms fit20
#print axioms ordinary_price
#print axioms partition_score
#print axioms full_score
end Grammar483
