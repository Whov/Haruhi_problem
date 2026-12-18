import LiteralHelpers560
import pairs.GreedyLocal

namespace SuperpermutationLowerBound.Refinement.LedgerHelpers560
open ChainReturns

def mean (g : ℕ) : ℕ := g*g+g-1
def loss (g : ℕ) (c : Chunk) : ℕ := mean g * c.chains.length - c.chains.sum
def cheap (g : ℕ) (c : Chunk) : Bool := decide (LiteralHelpers560.label g c ≠ 3)
def losses (g : ℕ) (w : List Chunk) : ℕ := (w.map (loss g)).sum

theorem pair_cap (g : ℕ) (hg : 3 ≤ g) :
    2*mean g = (onePeriod g-1)+(g-1) := by
  unfold mean onePeriod
  have h : 2 ≤ g*g := by nlinarith
  have h' : 1 ≤ g*(2*g+1) := by nlinarith
  have hpoly : g*(2*g+1)=2*(g*g)+g := by ring
  omega

theorem separator (g : ℕ) (hg : 3 ≤ g) (c : Chunk) (h : OneInterior g c)
    (hc : cheap g c = false) : 2 ≤ loss g c := by
  cases c with
  | single x =>
    change x ≤ g at h
    simp only [loss,Chunk.chains,List.length_singleton,Nat.mul_one,List.sum_singleton]
    unfold mean
    have : 3 ≤ g*g := by nlinarith
    omega
  | pair x y =>
    change x ≤ onePeriod g-1 ∧ y ≤ g-1 at h
    have hc' : LiteralHelpers560.label g (.pair x y) = 3 := by simpa [cheap] using hc
    have hx := Stitch559.code_separator h.1 h.2 hc'
    change 2 ≤ mean g*2-(x+y)
    rwa [Nat.mul_comm, pair_cap g hg]

theorem price_eq (g : ℕ) (hg : 3 ≤ g) (c : Chunk)
    (h : cheap g c = true) : Price558.loss (LiteralHelpers560.label g c) = loss g c := by
  have h' : LiteralHelpers560.label g c ≠ 3 := by simpa [cheap] using h
  cases c with
  | single x => exact False.elim (h' rfl)
  | pair x y =>
    have he := Stitch559.code_loss h'
    change _ = mean g*2-(x+y)
    rwa [Nat.mul_comm, pair_cap g hg]

theorem price_list (g : ℕ) (hg : 3 ≤ g) (w : List Chunk)
    (h : ∀ c ∈ w, cheap g c = true) :
    Price558.losses (w.map (LiteralHelpers560.label g)) = losses g w := by
  unfold Price558.losses losses
  rw [List.map_map]
  congr 1
  apply List.map_eq_map_iff.mpr
  intro c hc
  exact price_eq g hg c (h c hc)

theorem count_each (c : Chunk) : c.chains.length ≤ 2 := by cases c <;> simp [Chunk.chains]
theorem count (w : List Chunk) : (w.map Chunk.chains).flatten.length ≤ 2*w.length := by
  induction w with
  | nil => simp
  | cons c w ih =>
    simp only [List.map_cons,List.flatten_cons,List.length_append,List.length_cons]
    have h := count_each c
    omega

theorem interior_len (g : ℕ) (hg : 3 ≤ g) (c : Chunk) (h : OneInterior g c) :
    c.chains.sum ≤ mean g * c.chains.length := by
  cases c with
  | single x =>
    change x ≤ g at h
    change x ≤ mean g * 1
    simp only [Nat.mul_one,mean]
    have : 1 ≤ g*g := by nlinarith
    omega
  | pair x y =>
    change x ≤ onePeriod g-1 ∧ y ≤ g-1 at h
    change x+y ≤ mean g*2
    rw [Nat.mul_comm,pair_cap g hg]
    omega

theorem interior_sum (g : ℕ) (hg : 3 ≤ g) (w : List Chunk)
    (hi : ∀ c ∈ w, OneInterior g c) :
    (w.map Chunk.chains).flatten.sum + losses g w =
      mean g * (w.map Chunk.chains).flatten.length := by
  induction w with
  | nil => simp [losses]
  | cons c w ih =>
    have hr := ih (fun x hx => hi x (List.mem_cons_of_mem _ hx))
    have hc := interior_len g hg c (hi c (by simp))
    change (c.chains ++ (w.map Chunk.chains).flatten).sum + (loss g c+losses g w) =
      mean g * (c.chains ++ (w.map Chunk.chains).flatten).length
    simp only [List.sum_append,List.length_append,Nat.mul_add,loss]
    omega

theorem last_len (g : ℕ) (hg : 3 ≤ g) (c : Chunk) (h : OneFinal g c) :
    c.chains.sum ≤ mean g * c.chains.length + g*g := by
  have he := oneFinal_loss g hg c h
  have hμ : (mean g : ℚ) = oneMean g := by
    unfold mean oneMean
    rw [Nat.cast_sub (by nlinarith : 1 ≤ g*g+g)]
    push_cast
    ring
  rw [← hμ] at he
  cases c with
  | single x =>
    change x ≤ mean g * 1 + g*g
    simp only [Chunk.tile,Tile.loss,Nat.cast_one,mul_one] at he
    have hq : (x : ℚ) ≤ (mean g : ℚ)*1+(g : ℚ)*(g : ℚ) := by nlinarith
    exact_mod_cast hq
  | pair x y =>
    change x+y ≤ mean g * 2 + g*g
    simp only [Chunk.tile,Tile.loss,Nat.cast_ofNat] at he
    have hq : (x : ℚ)+(y : ℚ) ≤ (mean g : ℚ)*2+(g : ℚ)*(g : ℚ) := by nlinarith
    exact_mod_cast hq

end SuperpermutationLowerBound.Refinement.LedgerHelpers560
