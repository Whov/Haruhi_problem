import Literal559
import pairs.GreedyLocal

namespace SuperpermutationLowerBound.Refinement.ActualLedger559
open ChainReturns

def mean (g : ℕ) : ℕ := g*g+g-1
def loss (g : ℕ) (c : Chunk) : ℕ := mean g * c.chains.length - c.chains.sum
def cheap (g : ℕ) (c : Chunk) : Bool := decide (Literal559.label g c ≠ 3)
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
    have hc' : Literal559.label g (.pair x y) = 3 := by simpa [cheap] using hc
    have hx := Stitch559.code_separator h.1 h.2 hc'
    change 2 ≤ mean g*2-(x+y)
    rwa [Nat.mul_comm, pair_cap g hg]

theorem price_eq (g : ℕ) (hg : 3 ≤ g) (c : Chunk)
    (h : cheap g c = true) : Price558.loss (Literal559.label g c) = loss g c := by
  have h' : Literal559.label g c ≠ 3 := by simpa [cheap] using h
  cases c with
  | single x => exact False.elim (h' rfl)
  | pair x y =>
    have he := Stitch559.code_loss h'
    change _ = mean g*2-(x+y)
    rwa [Nat.mul_comm, pair_cap g hg]

theorem price_list (g : ℕ) (hg : 3 ≤ g) (w : List Chunk)
    (h : ∀ c ∈ w, cheap g c = true) :
    Price558.losses (w.map (Literal559.label g)) = losses g w := by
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

theorem priced17 {hk : 7 ≤ 17} {p : OverlapPath 17} {hp : IsBlockAligned p}
    (s : BlockAlignedLightSegment hk p hp)
    {ls : List ℕ} (real : RealizesChains 14 ls s.deficitString)
    {w : List Chunk} {f l : Chunk}
    (flat : ((w++[f,l]).map Chunk.chains).flatten = ls)
    (hi : ∀ c ∈ w, OneInterior 5 c)
    (hf : OneInterior 5 f) (hl : OneFinal 5 l) :
    2*(ls.sum : ℚ) ≤ 22271/202 + (11709/202 : ℚ)*((ls.length : ℚ)-1) := by
  have pay := Stitch559.mapped_charge (cheap 5) (loss 5)
    (a:=7) (b:=202) (C:=217) (by decide) w
    (fun x hx h => separator 5 (by decide) x (hi x hx) h) (by
      intro left mid right he hcheap
      obtain ⟨bit,hbit⟩ := Boundary559.boundary_factor real flat rfl ⟨left,right,he.symm⟩
      have hgood : ∀ c ∈ mid, Literal559.label 5 c ≠ 3 := by simpa [cheap] using hcheap
      have hh := Literal559.local17 s mid bit hgood hbit
      rwa [price_list 5 (by decide) mid hcheap] at hh)
  have hcnt := count w
  have hlenf := count_each f
  have hlenl := count_each l
  have intsum := interior_sum 5 (by decide) w hi
  have hfs := interior_len 5 (by decide) f hf
  have hls := last_len 5 (by decide) l hl
  simp only [show mean 5=29 by decide] at intsum hfs hls
  have hsplit : ls = (w.map Chunk.chains).flatten ++ f.chains ++ l.chains := by
    rw [←flat]; simp [List.append_assoc]
  have hchains : ls.length ≤ 2*w.length+4 := by
    rw [hsplit]; simp only [List.length_append]; omega
  have hlen : ls.sum + losses 5 w ≤ 29*ls.length+25 := by
    rw [hsplit]; simp only [List.sum_append,List.length_append,Nat.mul_add]; omega
  have hp : 7*(w.length : ℤ) ≤ 202*(losses 5 w : ℤ)+217 := by exact_mod_cast pay
  have hc : (ls.length : ℤ) ≤ 2*(w.length : ℤ)+4 := by exact_mod_cast hchains
  have hL : (ls.sum : ℤ)+(losses 5 w : ℤ) ≤ 29*(ls.length : ℤ)+25 := by exact_mod_cast hlen
  have hex := Stitch559.transfer17 hp hc hL
  have hq : 404*(ls.sum : ℚ) ≤ 11709*(ls.length : ℚ)+10562 := by exact_mod_cast hex
  linarith

theorem priced20 {hk : 7 ≤ 20} {p : OverlapPath 20} {hp : IsBlockAligned p}
    (s : BlockAlignedLightSegment hk p hp)
    {ls : List ℕ} (real : RealizesChains 17 ls s.deficitString)
    {w : List Chunk} {f l : Chunk}
    (flat : ((w++[f,l]).map Chunk.chains).flatten = ls)
    (hi : ∀ c ∈ w, OneInterior 6 c)
    (hf : OneInterior 6 f) (hl : OneFinal 6 l) :
    2*(ls.sum : ℚ) ≤ 22368/143 + (11718/143 : ℚ)*((ls.length : ℚ)-1) := by
  have pay := Stitch559.mapped_charge (cheap 6) (loss 6)
    (a:=8) (b:=143) (C:=161) (by decide) w
    (fun x hx h => separator 6 (by decide) x (hi x hx) h) (by
      intro left mid right he hcheap
      obtain ⟨bit,hbit⟩ := Boundary559.boundary_factor real flat rfl ⟨left,right,he.symm⟩
      have hgood : ∀ c ∈ mid, Literal559.label 6 c ≠ 3 := by simpa [cheap] using hcheap
      have hh := Literal559.local20 s mid bit hgood hbit
      rwa [price_list 6 (by decide) mid hcheap] at hh)
  have hcnt := count w
  have hlenf := count_each f
  have hlenl := count_each l
  have intsum := interior_sum 6 (by decide) w hi
  have hfs := interior_len 6 (by decide) f hf
  have hls := last_len 6 (by decide) l hl
  simp only [show mean 6=41 by decide] at intsum hfs hls
  have hsplit : ls = (w.map Chunk.chains).flatten ++ f.chains ++ l.chains := by
    rw [←flat]; simp [List.append_assoc]
  have hchains : ls.length ≤ 2*w.length+4 := by
    rw [hsplit]; simp only [List.length_append]; omega
  have hlen : ls.sum + losses 6 w ≤ 41*ls.length+36 := by
    rw [hsplit]; simp only [List.sum_append,List.length_append,Nat.mul_add]; omega
  have hp : 8*(w.length : ℤ) ≤ 143*(losses 6 w : ℤ)+161 := by exact_mod_cast pay
  have hc : (ls.length : ℤ) ≤ 2*(w.length : ℤ)+4 := by exact_mod_cast hchains
  have hL : (ls.sum : ℤ)+(losses 6 w : ℤ) ≤ 41*(ls.length : ℤ)+36 := by exact_mod_cast hlen
  have hex := Stitch559.transfer20 hp hc hL
  have hq : 286*(ls.sum : ℚ) ≤ 11718*(ls.length : ℚ)+10650 := by exact_mod_cast hex
  linarith

#print axioms priced17
#print axioms priced20
end SuperpermutationLowerBound.Refinement.ActualLedger559
