import PriceClass525
namespace SourceThreshold547
open PriceClass525

theorem ending_short_pays {m : ℕ} {t : Tile} (hi : interior m t)
    (h : endChain t≤m+1) :
    2*((Q m:ℤ)-m-4) ≤ score m t := by
  cases t with
  | single a =>
    simp only [endChain] at h
    simp only [score,M,Nat.cast_add]
    omega
  | pair a b =>
    change a≤M m ∧ _ at hi
    simp only [endChain] at h
    simp only [score]
    omega

theorem cheap_ends_long {m : ℕ} {t : Tile} (hi : interior m t)
    (h : score m t < 2*((Q m:ℤ)-m-4)) :
    m+2≤endChain t := by
  by_contra! hn
  exact (not_le_of_gt h) (ending_short_pays hi (by omega))

#print axioms ending_short_pays
end SourceThreshold547
