import Mathlib.Tactic
import Endpoint466
namespace Spacing468

def bit (b : Bool) : Nat := if b then 1 else 0

def heavy : List Bool → Nat
  | [] => 0
  | x::xs => bit x + heavy xs

def masks (p : Bool) : List Bool → List Bool
  | [] => []
  | [_] => []
  | x::y::ys => (p || x || y) :: masks x (y::ys)

theorem or_charge (p x y : Bool) : bit (p || x || y) ≤ bit p + bit x + bit y := by
  cases p <;> cases x <;> cases y <;> decide

theorem mark_head (p x : Bool) (xs : List Bool) :
    heavy (masks p (x::xs)) ≤ bit p+2*bit x+3*heavy xs := by
  cases xs with
  | nil => simp [masks,heavy]
  | cons y ys =>
    have h := mark_head x y ys
    have hu := or_charge p x y
    simp only [masks, heavy]
    omega
termination_by xs.length

theorem mark_budget (xs : List Bool) :
    heavy (masks false xs) ≤ 3*heavy xs := by
  cases xs with
  | nil => simp [masks,heavy]
  | cons x xs =>
    have h := mark_head false x xs
    simp only [show bit false = 0 from rfl, Nat.zero_add] at h
    simp only [heavy]
    omega

-- The extra flag can record at most the first and final spacing.
theorem mark_or (xs ys : List Bool) : heavy (List.zipWith (· || ·) xs ys) ≤ heavy xs+heavy ys := by
  induction xs generalizing ys with
  | nil => simp [heavy]
  | cons x xs ih =>
    cases ys with
    | nil => simp [heavy]
    | cons y ys =>
      have h := ih ys
      have hh := or_charge false x y
      simp only [Bool.false_or, show bit false = 0 from rfl, Nat.zero_add] at hh
      simp only [List.zipWith_cons_cons,heavy]
      omega

theorem mark_with_ends (xs ends : List Bool) (h : heavy ends ≤ 2) :
    heavy (List.zipWith (· || ·) (masks false xs) ends) ≤ 3*heavy xs+2 := by
  have := mark_budget xs
  have := mark_or (masks false xs) ends
  omega

-- True marks a separator: either a certified shorter spacing or an unpriced one.
def legal (m : Nat) : Nat → List Bool → Prop
  | _, [] => True
  | _, true::xs => legal m m xs
  | b, false::xs => 0 < b ∧ legal m (b-1) xs

theorem stretch_budget (m b : Nat) (xs : List Bool) (h : legal m b xs) :
    xs.length ≤ (m+1)*heavy xs+b := by
  induction xs generalizing b with
  | nil => simp [heavy]
  | cons x xs ih =>
    cases x with
    | false =>
      obtain ⟨hb,ht⟩ := h
      have hp := ih (b-1) ht
      simp only [heavy,bit, Bool.false_eq_true, ↓reduceIte, Nat.zero_add,List.length_cons]
      omega
    | true =>
      have hp := ih m h
      simp only [heavy,bit, ↓reduceIte,List.length_cons,Nat.mul_add,Nat.mul_one]
      omega

inductive Price where
  | max | short | unpriced

def Price.breakRun : Price → Bool
  | .max => false
  | _ => true

def Price.extra : Price → Nat
  | .unpriced => 1
  | _ => 0

def Price.save : Price → Nat
  | .short => 1
  | _ => 0

theorem heavy_map (ps : List Price) :
    heavy (ps.map Price.breakRun) = (ps.map Price.extra).sum + (ps.map Price.save).sum := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    cases p <;> simp only [List.map_cons, List.sum_cons, heavy, Price.breakRun, Price.extra, Price.save, bit, ↓reduceIte, Bool.false_eq_true] <;> omega

-- Per-spacing bounds length+save <= R+extra, summed on the same list as the separators.
theorem price_totals (R : Nat) (ds : List (Price × Nat))
    (h : ∀ p x, (p,x) ∈ ds → x+p.save ≤ R+p.extra) :
    (ds.map Prod.snd).sum + (ds.map fun z => z.1.save).sum ≤
      R*ds.length+(ds.map fun z => z.1.extra).sum := by
  induction ds with
  | nil => simp
  | cons z zs ih =>
    obtain ⟨p,x⟩ := z
    have hx := h p x (by simp)
    have hs := ih (fun p x hx => h p x (by simp [hx]))
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.mul_succ]
    omega

def classify (R : Nat) (mark : Bool) (len : Nat) : Price :=
  if mark then .unpriced else if len < R then .short else .max

theorem classify_local (R len : Nat) (mark : Bool) (h : len ≤ R+1)
    (hu : mark = false → len ≤ R) :
    len+(classify R mark len).save ≤ R+(classify R mark len).extra := by
  cases mark with
  | true => simpa [classify,Price.save,Price.extra] using h
  | false =>
    have h' := hu rfl
    by_cases ht : len < R
    · simp [classify, ht, Price.save, Price.extra]
    · simpa [classify, ht, Price.save, Price.extra] using h'

theorem classify_extra (R len : Nat) (b : Bool) :
    (classify R b len).extra = bit b := by
  cases b <;> by_cases h : len < R <;> simp [classify, bit, Price.extra, h]

-- Aggregate verifier on one jointly indexed list of spacing classes.
theorem aggregate (m R N d O ends : Nat) (ps : List (Price × Nat))
    (hR : 7 ≤ R)
    (hloc : ∀ p x, (p,x) ∈ ps → x+p.save ≤ R+p.extra)
    (hlong : legal m m ((ps.map Prod.fst).map Price.breakRun))
    (hu : (ps.map fun z => z.1.extra).sum ≤ 3*O+2)
    (hd : ps.length+O+1 ≤ d)
    (he : ends ≤ 2*R+1)
    (hN : N ≤ (ps.map Prod.snd).sum+ends+1) :
    ((m:ℤ)+1)*N ≤ (((m:ℤ)+1)*R-1)*d+((m:ℤ)+1)*(R+7) := by
  have hsum := price_totals R ps hloc
  have hcount := stretch_budget m m _ hlong
  rw [heavy_map] at hcount
  simp only [List.length_map,List.map_map,Function.comp_def] at hcount
  set ll : Nat := (ps.map Prod.snd).sum
  set ss : Nat := (ps.map fun z => z.1.save).sum
  set uu : Nat := (ps.map fun z => z.1.extra).sum
  apply Endpoint466.independent_budget ((m:ℤ)+1) R ps.length ll ss uu O d N ends
  · omega
  · exact_mod_cast hR
  · omega
  · exact_mod_cast hu
  · exact_mod_cast hsum
  · have h' : (ps.length:ℤ) ≤ ((m:ℤ)+1)*((uu:ℤ)+ss)+m := by
      exact_mod_cast hcount
    nlinarith only [h']
  · exact_mod_cast hd
  · exact_mod_cast he
  · exact_mod_cast hN

#print axioms aggregate
#print axioms classify_local
#print axioms classify_extra
#print axioms mark_with_ends
#print axioms stretch_budget
#print axioms heavy_map
#print axioms price_totals
end Spacing468
