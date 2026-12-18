import Assembly508
namespace Window509
open Window482 Grammar483 Cuts484
def Fits (s : Tariff) (b : ℤ) :=
    s.extra+s.run+3*s.partial+s.T*(2*s.q*(s.n-4)) ≤ s.T*(s.q*b)
theorem normalized_window {s rest} {b : ℤ} (hs : Rates s) (ss : Small s)
    (hf : Fits s b) (h : Partition s rest) (first : List Token)
    (hfirst : (first.map (Token.score s)).sum ≤ s.extra) :
    2*s.q*steps (first++rest) + 2*s.q*(s.n-4) -
      (s.q*(s.n-3)-s.c)*deficits (first++rest) ≤ s.q*b := by
  have h1 := partition_score hs ss h
  have hz : (List.map (Token.score s) (first++rest)).sum +
      s.T*(2*s.q*(s.n-4)) ≤ s.T*(s.q*b) := by
    simp only [List.map_append,List.sum_append]
    unfold Fits at hf
    omega
  rw [expand_score, ← mul_add] at hz
  apply le_of_mul_le_mul_left _ hs.1
  convert hz using 1; ring

theorem window {s} {b : ℤ} (hs : Rates s) (ss : Small s) (he : Fits s b)
    (xs fin : List Token) (hw : Well s xs) (hc : RunCap s xs)
    (hf : fin.length ≤ 1) (hv : ∀ x ∈ fin, x.valid s) :
    2*s.q*steps (xs++fin) + 2*s.q*(s.n-4) -
      (s.q*(s.n-3)-s.c)*deficits (xs++fin) ≤ s.q*b := by
  classical
  have cap : 0 ≤ s.extra := hs.2.2.2.2.1
  cases xs with
  | nil =>
    simpa using normalized_window hs ss he
      (parse ss.1 [] fin hw trivial hc hf hv) [] (by simpa using cap)
  | cons x rest =>
    by_cases hx : Extra s x
    · have hnext : NoExtraHead s rest := by
        cases rest with
        | nil => trivial
        | cons y ys => exact (hw.2.1 [] x y ys rfl).1 (Or.inr (Or.inr hx))
      have hsub : rest <:+ x::rest := ⟨[x],rfl⟩
      simpa using normalized_window hs ss he
        (parse ss.1 rest fin (well_suffix hw hsub) hnext (runCap_suffix hc hsub) hf hv)
        [x] (by simp [overfull hx])
    · simpa using normalized_window hs ss he
        (parse ss.1 (x::rest) fin hw hx hc hf hv) [] (by simpa using cap)

#print axioms window
end Window509
