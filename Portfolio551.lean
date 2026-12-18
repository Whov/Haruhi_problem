import Old551
import CombinedLower528
import Combined545
import Samples548
import Entry550

namespace Portfolio551
open SuperpermutationLowerBound.ChainReturns
set_option maxRecDepth 30000
set_option maxHeartbeats 2000000

/-- An archived cap at the first three sizes, and the algebraic cap thereafter. -/
noncomputable def zeroCap (m : ℕ) (hm : 4≤m) : ℕ :=
  if m=5 then 24 else if m=6 then 18 else if m=7 then 68 else DirectedWord548.gatedOrder m hm

theorem zeroCap_ok (m : ℕ) (hm : 4≤m) :
    2≤zeroCap m hm ∧ DirectedLedger526.HasCap m (zeroCap m hm) := by
  unfold zeroCap
  split_ifs with h5 h6 h7
  · subst m
    exact ⟨by decide, DirectedReturn526.cap18⟩
  · subst m
    exact ⟨by decide, DirectedReturn526.cap21⟩
  · subst m
    exact ⟨by decide, DirectedReturn526.cap24⟩
  · exact ⟨le_max_left _ _,DirectedWord548.gated_cap m hm⟩

noncomputable def zero (m : ℕ) (hm : 4≤m) : ℕ :=
  bound (3*m+2+1) (DirectedLedger548.gatedP m (zeroCap m hm))
    (DirectedLedger548.gatedT m (zeroCap m hm))

noncomputable def one (m : ℕ) : ℕ :=
  if m%3=0 then Entry550.improved (m/3) else Entry549.improved m

noncomputable def latest (n : ℕ) : ℕ :=
  if n%3=0 then
    if h : 4≤n/3-1 then zero (n/3-1) h else 0
  else if n%3=1 then one (n/3)
  else Combined545.lower (n/3)

/-- Retain the earlier uniform proof as a fallback wherever it applies. -/
noncomputable def lower (n : ℕ) : ℕ :=
  max (latest n) (if 26≤n then CombinedLower528.bound n else 0)

def Claim : Prop := ∀ n : ℕ, 17≤n → Almanac.LowerBoundAt n (lower n)

theorem latest_zero (m : ℕ) (hm : 4≤m) : latest (3*m+2+1) = zero m hm := by
  simp only [latest,show (3*m+2+1)%3=0 by omega,ite_true,
    show (3*m+2+1)/3-1=m by omega,dite_eq_left hm]

theorem latest_one (m : ℕ) : latest (3*m+1) = one m := by
  simp only [latest,show (3*m+1)%3=1 by omega,Nat.one_ne_zero,ite_false,ite_true,
    show (3*m+1)/3=m by omega]

theorem latest_two (g : ℕ) : latest (3*g+2) = Combined545.lower g := by
  simp only [latest,show (3*g+2)%3=2 by omega,show (2:ℕ)≠0 by decide,
    show (2:ℕ)≠1 by decide,ite_false,show (3*g+2)/3=g by omega]

theorem latest_checked (n : ℕ) (hn : 17≤n) : Almanac.LowerBoundAt n (latest n) := by
  intro w hw
  by_cases h0 : n%3=0
  · obtain ⟨m, hm, rfl⟩ : ∃ m : ℕ, 5≤m ∧ n=3*m+2+1 := ⟨n/3-1,by omega,by omega⟩
    rw [latest_zero m (by omega)]
    obtain ⟨hr,hc⟩ := zeroCap_ok m (by omega)
    exact DirectedWord548.gated_with_cap m _ (by omega) hr hc w hw
  by_cases h1 : n%3=1
  · obtain ⟨m, hm, rfl⟩ : ∃ m : ℕ, 6≤m ∧ n=3*m+1 :=
      ⟨n/3,by omega,by omega⟩
    rw [latest_one]
    by_cases ht : m%3=0
    · obtain ⟨k,rfl⟩ : ∃ k : ℕ, m=3*k := ⟨m/3,by omega⟩
      rw [one, if_pos (show (3*k)%3=0 by omega), show (3*k)/3=k by omega]
      exact Entry550.checked k (by omega) w hw
    · rw [one, if_neg ht]
      exact Entry549.checked m hm w hw
  · obtain ⟨g,hg,rfl⟩ : ∃ g : ℕ, 5≤g ∧ n=3*g+2 := ⟨n/3,by omega,by omega⟩
    rw [latest_two]
    exact Combined545.checked g hg w hw

theorem checked : Claim := by
  intro n hn w hw
  unfold lower
  apply max_le
  · exact latest_checked n hn w hw
  · split_ifs with h
    · exact CombinedLower528.checked n h w hw
    · exact Nat.zero_le _

theorem latest17 : latest 17 = 377929702570978 := 
  calc
    latest 17 = Combined545.lower 5 := latest_two 5
    _ = 377929702570978 := by
      change EntryOdd544.value 5 = _
      exact OddFinite545.exact17

theorem latest18 : latest 18 = 6779149503715131 := 
  calc
    latest 18 = zero 5 (by decide) := latest_zero 5 (by decide)
    _ = 6779149503715131 := by
      unfold zero zeroCap DirectedLedger548.gatedP DirectedLedger526.newP DirectedLedger548.gatedT
        TightLedger547.stride DirectedPacking.priceP DirectedPacking.priceT
        bound lam intercept
      dsimp only
      rw [←Int.ceil_toNat,Rat.ceil_def']
      decide +kernel

theorem latest19 : latest 19 = 128405663871953090 := 
  calc
    latest 19 = one 6 := latest_one 6
    _ = 128405663871953090 := by
      change Entry550.improved 2 = _
      exact Entry550.n19

theorem latest20 : latest 20 = 2560989430180511340 := 
  calc
    latest 20 = Combined545.lower 6 := latest_two 6
    _ = 2560989430180511340 := by
      change Entry543.value 6 = _
      decide +kernel

theorem latest21 : latest 21 = 53646169306336625348 := 
  calc
    latest 21 = zero 6 (by decide) := latest_zero 6 (by decide)
    _ = 53646169306336625348 := by
      unfold zero zeroCap DirectedLedger548.gatedP DirectedLedger526.newP DirectedLedger548.gatedT
        TightLedger547.stride DirectedPacking.priceP DirectedPacking.priceT
        bound lam intercept
      dsimp only
      rw [←Int.ceil_toNat,Rat.ceil_def']
      decide +kernel

theorem latest22 : latest 22 = 1177536880714520341967 := 
  calc
    latest 22 = one 7 := latest_one 7
    _ = 1177536880714520341967 := by
      change Entry549.improved 7 = _
      exact Entry549.n22

theorem latest23 : latest 23 = 27027341914077614362149 := 
  calc
    latest 23 = Combined545.lower 7 := latest_two 7
    _ = 27027341914077614362149 := by
      change EntryOdd544.value 7 = _
      exact OddFinite545.exact23

theorem latest24 : latest 24 = 647429094760881934303471 := 
  calc
    latest 24 = zero 7 (by decide) := latest_zero 7 (by decide)
    _ = 647429094760881934303471 := by
      unfold zero zeroCap DirectedLedger548.gatedP DirectedLedger526.newP DirectedLedger548.gatedT
        TightLedger547.stride DirectedPacking.priceP DirectedPacking.priceT
        bound lam intercept
      dsimp only
      rw [←Int.ceil_toNat,Rat.ceil_def']
      decide +kernel

theorem latest25 : latest 25 = 16157609068778373072415405 := 
  calc
    latest 25 = one 8 := latest_one 8
    _ = 16157609068778373072415405 := by
      change Entry549.improved 8 = _
      exact Entry549.n25

theorem strict (n : ℕ) (hn : 17≤n) : GeneralThree.secondBound n < lower n := by
  by_cases h : 26≤n
  · exact lt_of_lt_of_le (CombinedLower528.strict n h) (by simp only [lower, if_pos h]; exact le_max_right _ _)
  · have hs : GeneralThree.secondBound n < latest n := by
      interval_cases n
      · rw [Old551.old17,latest17]; decide
      · rw [Old551.old18,latest18]; decide
      · rw [Old551.old19,latest19]; decide
      · rw [Old551.old20,latest20]; decide
      · rw [Old551.old21,latest21]; decide
      · rw [Old551.old22,latest22]; decide
      · rw [Old551.old23,latest23]; decide
      · rw [Old551.old24,latest24]; decide
      · rw [Old551.old25,latest25]; decide
    exact lt_of_lt_of_le hs (le_max_left _ _)

theorem extra15 : Almanac.LowerBoundAt 15 1401154861078 := Samples548.word15

theorem extra15_gain : GeneralThree.secondBound 15 + 162 = 1401154861078 := by
  rw [Old551.old15]

#print axioms checked
#print axioms strict
#print axioms extra15
#print axioms extra15_gain
end Portfolio551
