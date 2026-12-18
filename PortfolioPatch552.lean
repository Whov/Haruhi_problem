import DoubleGate552
import LiteralCaps552
namespace PortfolioPatch552

def selected (n : ℕ) : ℕ :=
  if n=16 then 22318554325075
  else if n=19 then 128405663871975648
  else if n=22 then 1177536880729508904316
  else if n=25 then 16157609068778478735921340
  else 0

theorem local_checked (n : ℕ) : Almanac.LowerBoundAt n (selected n) := by
  intro w hw
  by_cases h16 : n=16
  · subst n
    exact DoubleGate552.word16 w hw
  by_cases h19 : n=19
  · subst n
    exact LiteralCaps552.word19 w hw
  by_cases h22 : n=22
  · subst n
    exact LiteralCaps552.word22 w hw
  by_cases h25 : n=25
  · subst n
    exact LiteralCaps552.word25 w hw
  simpa only [selected,if_neg h16,if_neg h19,if_neg h22,if_neg h25] using Nat.zero_le w.length

/-- Combine these new terms with any already proved general covering bound. -/
def upgraded (base : ℕ → ℕ) (n : ℕ) := max (base n) (selected n)

theorem upgrade_checked (base : ℕ → ℕ) (h : ∀ n, 15≤n → Almanac.LowerBoundAt n (base n))
    (n : ℕ) (hn : 15≤n) : Almanac.LowerBoundAt n (upgraded base n) := by
  intro w hw
  exact max_le (h n hn w hw) (local_checked n w hw)

def SelectedLower : Prop :=
  Almanac.LowerBoundAt 16 22318554325075 ∧
    Almanac.LowerBoundAt 19 128405663871975648 ∧
    Almanac.LowerBoundAt 22 1177536880729508904316 ∧
    Almanac.LowerBoundAt 25 16157609068778478735921340

theorem checked : SelectedLower :=
  ⟨DoubleGate552.word16, LiteralCaps552.word19, LiteralCaps552.word22, LiteralCaps552.word25⟩

#print axioms checked
#print axioms upgrade_checked
end PortfolioPatch552
