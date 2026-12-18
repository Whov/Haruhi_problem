import ZeroLedger525
import PriceClass525
namespace LedgerFit525
open ZeroLedger525 PriceClass525
def tag : Node → Tag
 | .H=>.H | .Z=>.Z | .A _=>.A | .S=>.S | .C=>.C | .B=>.B

/-- The candidate edges that actually cost zero, embedded in the ranked model. -/
theorem to_ranked {x y : Node} (h : allowed (tag x) (tag y))
    (ha : ∀ i j, x=.A i → y=.A j → j=i+1) : ZeroEdge x y := by
  cases x <;> cases y <;> simp [tag,allowed] at h
  · exact .hz
  · exact .hb
  · exact .za
  · exact .zc
  · rename_i i j
    have e := ha i j rfl rfl
    subst j
    exact .aa
  · exact .ac
  · exact .sa
  · exact .sc

def delta (s : Node→ℤ) (x y : Node) : ℤ :=
  s y + potential (tag y) - potential (tag x)

theorem priced_edge {s : Node→ℤ} {x y : Node}
    (hx : scoreFits (tag x) (s x)) (hy : scoreFits (tag y) (s y))
    (forbid : (tag y=.Z ∨ tag y=.B) → 2<s x ∧ potential (tag x)=0)
    (ha : ∀ i j, x=.A i → y=.A j → j=i+1) :
    0≤delta s x y ∧ ((delta s x y).toNat=0 → ZeroEdge x y) := by
  obtain ⟨hn,hg⟩ := zero_graph hx hy forbid
  refine ⟨hn,fun h => to_ranked (hg ?_) ha⟩
  have he := Int.toNat_of_nonneg hn
  rw [show (s y + potential (tag y) - potential (tag x)).toNat = 0 from h] at he
  omega
#print axioms priced_edge
end LedgerFit525
