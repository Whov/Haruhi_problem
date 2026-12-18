import Aggregate480
namespace Window482
open List

structure Tariff where
  T : Int
  q : Int
  c : Int
  n : Int
  cap : Int

def t17 : Tariff := ⟨2290,132741,4580,17,1159500280⟩
def t20 : Tariff := ⟨1889,154793,3778,20,1119670748⟩

def Tariff.extra (s : Tariff) := s.T*(2*s.c+2*s.q)
def Tariff.run (s : Tariff) := s.cap+s.T*(2*s.c)
def Tariff.partial (s : Tariff) := s.T*(2*s.q*(s.n-2))

def Tariff.toll (s : Tariff) (short extra : Bool) :=
  if short then s.T*(2*s.c-4*s.q)
  else s.T*(5*s.c-s.q*(s.n-7)) + if extra then s.extra else 0

def Rates (s : Tariff) : Prop :=
  0 < s.T ∧ 0 ≤ s.q ∧ 0 ≤ s.run ∧ 0 ≤ s.partial ∧ 0 ≤ s.extra ∧
  (∀ short extra, s.run+s.toll short extra ≤ 0) ∧
  s.extra+s.run+3*s.partial ≤ s.T*s.q*150

theorem rates17 : Rates t17 := by
  unfold Rates
  refine ⟨by decide,by decide,by decide,by decide,by decide,?_,by decide⟩
  intro sh ex; cases sh <;> cases ex <;> decide

theorem rates20 : Rates t20 := by
  unfold Rates
  refine ⟨by decide,by decide,by decide,by decide,by decide,?_,by decide⟩
  intro sh ex; cases sh <;> cases ex <;> decide

-- A completed payment can follow a retained run, or pay for a zero-length run.
def Paid (s : Tariff) (w : List Int) : Prop :=
  ∃ run pay : List Int, ∃ short extra : Bool,
    w = run ++ pay ∧ run.sum ≤ s.run ∧ pay.sum ≤ s.toll short extra

-- A terminal fragment consists of a final run (possibly empty) and no
-- more than three separately charged incomplete contributions.
def Terminal (s : Tariff) (w : List Int) : Prop :=
  ∃ run tail : List Int, w = run ++ tail ∧ run.sum ≤ s.run ∧
    tail.length ≤ 3 ∧ ∀ x ∈ tail, x ≤ s.partial

theorem paid_nonpositive {s w} (hs : Rates s) (hp : Paid s w) : w.sum ≤ 0 := by
  obtain ⟨r,p,a,b,rfl,hr,hp⟩ := hp
  rw [List.sum_append]
  have hh := hs.2.2.2.2.2.1 a b
  omega

theorem sum_bound (xs : List Int) (M : Int) (h : ∀ x ∈ xs, x ≤ M) :
    xs.sum ≤ (xs.length:ℤ)*M := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hh := h x (by simp)
    have ht := ih (fun y hy => h y (by simp [hy]))

    simp [add_mul]
    linarith

theorem tail_cap {s w} (hs : Rates s) (h : Terminal s w) :
    w.sum ≤ s.run+3*s.partial := by
  obtain ⟨r,t,rfl,hr,hlen,ht⟩ := h
  rw [List.sum_append]
  have h' := sum_bound t s.partial ht
  have h3 := mul_le_mul_of_nonneg_right
    (show (t.length:ℤ) ≤ 3 by exact_mod_cast hlen) hs.2.2.2.1
  linarith

-- The cut is an actual prefix with a strictly shorter remainder.  Requiring
-- this on every suffix is enough; no global choice of compatible cuts.
def LocalCover (s : Tariff) (w : List Int) : Prop :=
  ∀ ws : List Int, ws <:+ w → Terminal s ws ∨
    ∃ pay rest, ws = pay ++ rest ∧ pay ≠ [] ∧ Paid s pay

theorem greedy (s : Tariff) (w : List Int) (hs : Rates s) (h : LocalCover s w) :
    w.sum ≤ s.run+3*s.partial := by
  rcases h w ⟨[],by simp⟩ with ht | ⟨pay,rest,rfl,hne,hpay⟩
  · exact tail_cap hs ht
  · have hr : LocalCover s rest := fun ws hw => h ws (hw.trans ⟨pay,rfl⟩)
    have hlt : rest.length < (pay++rest).length := by
      have := List.length_pos_iff.mpr hne
      simp
      omega
    have hh := greedy s rest hs hr
    rw [List.sum_append]
    have hp := paid_nonpositive hs hpay
    linarith
termination_by w.length

theorem window_score (s : Tariff) (first : Int) (rest : List Int)
    (hs : Rates s) (hfirst : first ≤ s.extra) (h : LocalCover s rest) :
    first+rest.sum ≤ s.T*s.q*150 := by
  have hh := greedy s rest hs h
  have h' := hs.2.2.2.2.2.2
  linarith

def num (n q : Nat) := 2*q*(n-2).factorial-2*q*(n-2)-150*q
def den (n q c : Nat) := q*(n*n-4*n+1)-c*(n-1)
def hpv (n : Nat) := n.factorial+(n-1).factorial+(n-2).factorial+n-3
def conditional (n q c : Nat) := hpv n + (num n q + den n q c - 1) / den n q c


theorem partial_token (s : Tariff) (m d : Int)
    (hs : Rates s) (hm : m ≤ s.n-3) (hd : 0 ≤ d)
    (hc : s.c ≤ s.q*(s.n-3)) :
    s.T*(2*s.q*(m+1)-(s.q*(s.n-3)-s.c)*d) ≤ s.partial := by
  have h1 := mul_le_mul_of_nonneg_left (show m+1 ≤ s.n-2 by omega)
    (show 0 ≤ 2*s.q by have := hs.2.1; omega)
  have h2 := mul_nonneg (sub_nonneg.mpr hc) hd
  apply mul_le_mul_of_nonneg_left _ (le_of_lt hs.1)
  omega

theorem conditional17 : conditional 17 132741 4580 = 377929702570911+7 :=
  by decide +kernel

theorem conditional20 : conditional 20 154793 3778 = 2560989430180292444+20742 :=
  by decide +kernel

#print axioms window_score
#print axioms partial_token
#print axioms conditional17
#print axioms conditional20
end Window482
