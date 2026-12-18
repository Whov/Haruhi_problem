import Local477
namespace Priced478
open Local477 Spacing468
abbrev Rec := Local477.Record
def loss (x : Rec) := x.1.2
def width (x : Rec) := x.2+1
def heavyDef (x : Rec) : Bool := decide (loss x ≠ 1)
def mark (p : Option Rec) (x : Rec) : Bool :=
  (p.map heavyDef).getD true || heavyDef x

def priced (R : Nat) (p : Option Rec) : List Rec → List (Price × Nat)
  | [] | [_] => []
  | x::y::ys => (classify R (mark p x) (width x), width x) :: priced R (some x) (y::ys)

theorem extra_cons (R : Nat) (p : Option Rec) (x y : Rec) (ys : List Rec) :
    ((priced R p (x::y::ys)).map fun z => z.1.extra).sum =
      bit (mark p x) + ((priced R (some x) (y::ys)).map fun z => z.1.extra).sum := by
  simp [priced,classify_extra]

theorem extra_bound (R : Nat) (p : Option Rec) (xs : List Rec) :
    ((priced R p xs).map fun z => z.1.extra).sum ≤
    bit ((p.map heavyDef).getD true) + 2*heavy (xs.map heavyDef) := by
  cases xs with
  | nil => simp [priced,heavy]
  | cons x xs =>
    cases xs with
    | nil => simp [priced]
    | cons y ys =>
      have ht := extra_bound R (some x) (y::ys)
      have hh := or_charge false ((p.map heavyDef).getD true) (heavyDef x)
      rw [extra_cons]
      simp only [Option.map_some,Option.getD_some] at ht
      change _ ≤ bit (heavyDef x) + 2*(bit (heavyDef y)+heavy (ys.map heavyDef)) at ht
      simp only [Bool.false_or,show bit false = 0 from rfl,Nat.zero_add] at hh
      simp only [mark,List.map_cons,heavy]
      omega
termination_by xs.length

theorem lengths (R : Nat) (p : Option Rec) (xs : List Rec) :
    (priced R p xs).length = xs.length-1 ∧
    ((priced R p xs).map Prod.snd).sum = (xs.dropLast.map width).sum := by
  cases xs with
  | nil => simp [priced]
  | cons x xs =>
    cases xs with
    | nil => simp [priced]
    | cons y ys =>
      obtain ⟨h1,h2⟩ := lengths R (some x) (y::ys)
      simp only [priced,List.length_cons,List.map_cons,List.sum_cons, List.dropLast_cons_cons] at *
      omega
termination_by xs.length

theorem loss_budget (xs : List Rec) (h : ∀ x ∈ xs, 1 ≤ loss x) :
    xs.length + heavy (xs.map heavyDef) ≤ (xs.map loss).sum := by
  induction xs with
  | nil => simp [heavy]
  | cons x xs ih =>
    have h1 := h x (by simp)
    have hs := ih (fun y hy => h y (by simp [hy]))
    have h2 : 1 + bit (heavyDef x) ≤ loss x := by
      by_cases hx : loss x = 1 <;> simp [heavyDef,bit,hx] <;> omega
    simp only [List.length_cons,List.map_cons,heavy,List.sum_cons]
    omega

def Tight (R : Nat) (a b : Rec) : Prop :=
  loss a = 1 → loss b = 1 → width b ≤ R

def TightList (R : Nat) (xs : List Rec) : Prop :=
  ∀ a b pre post, xs = pre ++ a::b::post → Tight R a b

theorem local_price (R : Nat) (p : Option Rec) (xs : List Rec)
    (hall : ∀ x ∈ xs, width x ≤ R+1)
    (hadj : TightList R xs)
    (hprev : ∀ a b tail, p = some a → xs = b::tail → Tight R a b) :
    ∀ k j, (k,j) ∈ priced R p xs → j+k.save ≤ R+k.extra := by
  cases xs with
  | nil => simp [priced]
  | cons x xs =>
    cases xs with
    | nil => simp [priced]
    | cons y ys =>
      intro k j hj
      simp only [priced,List.mem_cons] at hj
      rcases hj with hj|hj
      · cases hj
        refine classify_local R _ _ (hall x (by simp)) ?_
        intro hm
        cases p with
        | none => simp [mark] at hm
        | some a =>
          simp [mark,heavyDef] at hm
          exact hprev a x (y::ys) rfl rfl hm.1 hm.2
      · refine local_price R (some x) (y::ys) (fun a ha => hall a (by simp [ha])) ?_ ?_ k j hj
        · intro a b pre post he
          apply hadj a b (x::pre) post
          simp only [List.cons_append]
          rw [← he]
        · intro a b tail e1 e2
          cases e1
          cases e2
          exact hadj x y [] ys rfl
termination_by xs.length

#print axioms local_price
#print axioms extra_bound
#print axioms loss_budget
#print axioms lengths

open Spine473 Caps476 in
theorem from_cells (g R : Nat) (cs : List Pack474.C)
    (hgood : ∀ c ∈ cs, Pack474.good g c)
    (hcap : ∀ z j, (z,j) ∈ (split cs).2 → j < R+1)
    (htight : ∀ (a b : List Rec) w v i j,
      (split cs).2 = a ++ ((w,1),i)::((v,1),j)::b → j+1 < R+1) :
    let xs : List Rec := (split cs).2
    let ps := priced R none xs
    (∀ k j, (k,j) ∈ ps → j+k.save ≤ R+k.extra) ∧
    (ps.map fun z => z.1.extra).sum ≤ 2*heavy (xs.map heavyDef)+1 ∧
    ps.length = xs.length-1 ∧
    (ps.map Prod.snd).sum = (xs.dropLast.map width).sum ∧
    xs.length + heavy (xs.map heavyDef) ≤ (xs.map loss).sum := by
  dsimp only
  refine ⟨local_price R none _ ?_ ?_ (by simp), ?_, (lengths R none _).1,
    (lengths R none _).2, loss_budget _ ?_⟩
  · rintro ⟨z,j⟩ hm
    have h := hcap z j hm
    simpa [width] using Nat.succ_le_of_lt h
  · rintro ⟨⟨w,d⟩,i⟩ ⟨⟨v,e⟩,j⟩ a b hs hd he
    change d = 1 at hd
    change e = 1 at he
    subst d
    subst e
    have h := htight a b w v i j hs
    exact Nat.le_of_lt_succ h
  · simpa [bit,Nat.add_comm] using extra_bound R none (split cs).2
  · rintro ⟨⟨w,d⟩,j⟩ hm
    exact (hgood (.defect (w,d)) (record_member hm)).2.1

#print axioms from_cells
end Priced478
