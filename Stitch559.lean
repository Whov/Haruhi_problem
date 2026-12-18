import Std

/- Aggregate the local price estimates without double-counting separators. -/
namespace Stitch559
inductive Runs where
  | last (count loss : Nat)
  | more (count loss separatorLoss : Nat) (tail : Runs)

def Runs.count : Runs → Nat
  | .last m _ => m
  | .more m _ _ tail => m + 1 + tail.count

def Runs.loss : Runs → Nat
  | .last _ d => d
  | .more _ d x tail => d + x + tail.loss

def Runs.Good (a b C : Nat) : Runs → Prop
  | .last m d => a*m ≤ b*d+C
  | .more m d x tail => a*m ≤ b*d+C ∧ 2 ≤ x ∧ tail.Good a b C

/-- A costly separator can absorb both one excess endpoint allowance and
its own count, provided it costs at least two and the price margin fits. -/
theorem Runs.charge {a b C : Nat} (margin : C+a ≤ 2*b)
    (r : Runs) (h : r.Good a b C) :
    a*r.count ≤ b*r.loss+C := by
  induction r with
  | last m d => exact h
  | more m d x tail ih =>
    obtain ⟨localPay,hx,rest⟩ := h
    have tailPay := ih rest
    have sepPay : 2*b ≤ b*x := by
      rw [Nat.mul_comm 2 b]
      exact Nat.mul_le_mul_left b hx
    simp only [Runs.count,Runs.loss,Nat.mul_add,Nat.mul_one]
    omega

theorem charge17 (r : Runs) (h : r.Good 7 202 217) :
    7*r.count ≤ 202*r.loss+217 := r.charge (by decide) h

theorem charge20 (r : Runs) (h : r.Good 8 143 161) :
    8*r.count ≤ 143*r.loss+161 := r.charge (by decide) h

#print axioms Runs.charge
#print axioms charge17
#print axioms charge20
end Stitch559

namespace Stitch559
def itemLoss : Sum Nat Nat → Nat := Sum.elim id id

private theorem cheap_sum (w : List Nat) :
    ((w.map Sum.inl : List (Sum Nat Nat)).map itemLoss).sum = w.sum := by
  induction w <;> simp_all [itemLoss]

/-- Price a whole list given bounds for all its all-cheap contiguous factors.
Cheap and costly entries carry the same additive loss currency. -/
theorem charge_word {a b C : Nat} (margin : C+a ≤ 2*b)
    (w : List (Sum Nat Nat))
    (cost : ∀ x, Sum.inr x ∈ w → 2 ≤ x)
    (localPay : ∀ l (cheap : List Nat) r, w = l ++ cheap.map Sum.inl ++ r →
      a*cheap.length ≤ b*cheap.sum+C) :
    a*w.length ≤ b*(w.map itemLoss).sum+C := by
  have aux (tail : List (Sum Nat Nat)) (pre : List Nat)
      (prices : ∀ l (cheap : List Nat) r, pre.map Sum.inl ++ tail = l ++ cheap.map Sum.inl ++ r →
        a*cheap.length ≤ b*cheap.sum+C)
      (costs : ∀ x, Sum.inr x ∈ tail → 2 ≤ x) :
      a*(pre.length + tail.length) ≤ b*(pre.sum+(tail.map itemLoss).sum)+C := by
    induction tail generalizing pre with
    | nil =>
      simpa using prices [] pre [] (by simp)
    | cons x tail ih =>
      cases x with
      | inl c =>
        have hp : (pre++[c]).map Sum.inl ++ tail = pre.map Sum.inl ++ Sum.inl c :: tail := by
          simp [List.map_append, List.append_assoc]
        have h := ih (pre++[c]) (by simpa only [hp] using prices)
          (fun x hx => costs x (List.mem_cons_of_mem _ hx))
        simp only [List.length_append,List.sum_append,List.length_cons,List.map_cons,List.sum_cons,
          List.length_nil,List.sum_nil,Nat.zero_add,Nat.add_zero,Nat.mul_add,Nat.mul_one] at h ⊢
        have hc : itemLoss (.inl c) = c := rfl
        rw [hc]
        omega
      | inr c =>
        have hpre := prices [] pre (Sum.inr c :: tail) (by simp)
        have htail := ih [] (by
          intro l cheap r ht
          simp only [List.map_nil,List.nil_append] at ht
          apply prices (pre.map Sum.inl ++ [Sum.inr c] ++ l) cheap r
          simpa [List.append_assoc] using ht) (fun x hx => costs x (List.mem_cons_of_mem _ hx))
        have htwo : 2*b ≤ b*c := by
          rw [Nat.mul_comm 2 b]
          exact Nat.mul_le_mul_left b (costs c (by simp))
        simp only [List.length_nil,Nat.zero_add,List.sum_nil] at htail
        simp only [List.length_cons,List.map_cons,List.sum_cons,Nat.mul_add,Nat.mul_one]
        have hc : itemLoss (.inr c) = c := rfl
        rw [hc]
        omega
  simpa using aux w [] (by simpa using localPay) cost

#print axioms charge_word
end Stitch559

namespace Stitch559
/-- Apply the separator ledger directly to a list of arbitrary chunks. -/
theorem mapped_charge {α : Type} (cheap : α → Bool) (loss : α → Nat)
    {a b C : Nat} (margin : C+a ≤ 2*b) (w : List α)
    (sep : ∀ x ∈ w, cheap x = false → 2 ≤ loss x)
    (run : ∀ l mid r : List α, w = l ++ mid ++ r →
      (∀ x ∈ mid, cheap x = true) → a*mid.length ≤ b*(mid.map loss).sum+C) :
    a*w.length ≤ b*(w.map loss).sum+C := by
  let f (x : α) : Sum Nat Nat := if cheap x then .inl (loss x) else .inr (loss x)
  have ret (xs : List α) : (xs.map f).map itemLoss = xs.map loss := by
    rw [List.map_map]
    apply List.map_eq_map_iff.mpr
    intro x _
    cases hx : cheap x <;> simp [f, hx, itemLoss]
  have h := charge_word margin (w.map f) (by
    intro x hx
    obtain ⟨y,hy,hd⟩ := List.mem_map.mp hx
    cases h : cheap y <;> simp [f,h] at hd
    subst x
    exact sep y hy h) (by
    intro l mid r h
    rw [List.append_assoc] at h
    obtain ⟨wl,wt,hw,hl,ht⟩ := List.map_eq_append_iff.mp h
    obtain ⟨wm,wr,hs,hm,hr⟩ := List.map_eq_append_iff.mp ht
    have allCheap : ∀ x ∈ wm, cheap x = true := by
      intro x hx
      have he : f x ∈ mid.map Sum.inl := by rw [←hm]; exact List.mem_map.mpr ⟨x,hx,rfl⟩
      obtain ⟨y,hy,heq⟩ := List.mem_map.mp he
      cases h : cheap x <;> simp [f,h] at heq ⊢
    have hlen := congrArg List.length hm
    simp only [List.length_map] at hlen
    have hcost : wm.map loss = mid := by
      rw [←ret,hm,List.map_map]
      change mid.map id = mid
      simp
    have hp := run wl wm wr (by simpa [hs,List.append_assoc] using hw) allCheap
    rwa [hlen,hcost] at hp)
  simpa only [List.length_map,ret] using h
#print axioms mapped_charge
end Stitch559

namespace Stitch559
/-- Transfer aggregate prices to the scaled affine chain-length bound. -/
theorem endpoint {a b C μ F m d k L : Int} (a0 : 0 ≤ a) (b0 : 0 ≤ b)
    (price : a*m ≤ b*d+C) (chains : k ≤ 2*m+4)
    (len : L+d ≤ μ*k+F) :
    (2*b)*L ≤ (2*b*μ-a)*k + 2*b*F+4*a+2*C := by
  have hchain := Int.mul_le_mul_of_nonneg_left chains a0
  have hlen := Int.mul_le_mul_of_nonneg_left len b0
  simp only [Int.mul_add,Int.sub_mul,Int.mul_assoc] at *
  have hcomm : a*2 = 2*a := Int.mul_comm a 2
  have hfour : a*4 = 4*a := Int.mul_comm a 4
  rw [←Int.mul_assoc a 2 m,hcomm,Int.mul_assoc] at hchain
  rw [hfour] at hchain
  omega

#print axioms endpoint
end Stitch559

namespace Stitch559
/-- Cheap pair classification requires only rectangular chain-length caps. -/
theorem unit_rectangle {A B x y : Nat} (hx : x ≤ A) (hy : y ≤ B) :
    let d := A+B-(x+y)
    (d=0 ∧ x=A ∧ y=B) ∨
    (d=1 ∧ ((x+1=A ∧ y=B) ∨ (x=A ∧ y+1=B))) ∨ 2≤d := by
  dsimp
  by_cases h0 : A+B-(x+y)=0
  · exact Or.inl ⟨h0,by omega,by omega⟩
  by_cases h1 : A+B-(x+y)=1
  · refine Or.inr (Or.inl ⟨h1,?_⟩)
    by_cases he : x=A
    · exact Or.inr ⟨he,by omega⟩
    · exact Or.inl ⟨by omega,by omega⟩
  · exact Or.inr (Or.inr (by omega))

theorem transfer17 {m d k L : Int} (price : 7*m ≤ 202*d+217)
    (chains : k ≤ 2*m+4) (len : L+d ≤ 29*k+25) :
    404*L ≤ 11709*k+10562 := by
  have h := endpoint (a:=7) (b:=202) (C:=217) (μ:=29) (F:=25)
    (by decide) (by decide) price chains len
  omega

theorem transfer20 {m d k L : Int} (price : 8*m ≤ 143*d+161)
    (chains : k ≤ 2*m+4) (len : L+d ≤ 41*k+36) :
    286*L ≤ 11718*k+10650 := by
  have h := endpoint (a:=8) (b:=143) (C:=161) (μ:=41) (F:=36)
    (by decide) (by decide) price chains len
  omega

#print axioms unit_rectangle
#print axioms transfer17
#print axioms transfer20
end Stitch559
