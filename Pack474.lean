import Spine473
namespace Pack474
open Spine473 Defect464 Partition467 PeriodTable464
set_option maxHeartbeats 1600000

def P (g : Nat) := g*(2*g+1)
def lrep (g x : Nat) := repeated (longWord (3*g)) x
def gap (g x : Nat) := lrep g x ++ shortWord (3*g)

def actual (g : Nat) : List Nat → List Nat
  | [] => []
  | [x] => lrep g x
  | x::y::xs => gap g x ++ actual g (y::xs)

abbrev C := Cell (List Nat × Nat)

def singleCell (g x : Nat) : C := .defect (gap g x,singleLoss (P g) g x)
def pairCell (g x y : Nat) : C :=
  if pairLoss (P g) g x y = 0 then .max
  else .defect (gap g x ++ gap g y,pairLoss (P g) g x y)
def loss : C → Nat
  | .max => 0
  | .defect a => a.2

theorem single_write (g x : Nat) (cs : List C) :
    render g Prod.fst (singleCell g x::cs) = gap g x ++ render g Prod.fst cs := rfl

theorem pair_write (g x y : Nat) (hx : x+2 ≤ P g) (hy : y+2 ≤ g) (cs : List C) :
    render g Prod.fst (pairCell g x y::cs) = (gap g x ++ gap g y) ++ render g Prod.fst cs := by
  by_cases h : pairLoss (P g) g x y = 0
  · obtain ⟨px,py⟩ := (pair_zero (P g) g x y hx hy).mp h
    have hpx : x = P g-2 := by omega
    have hpy : y = g-2 := by omega
    simp [pairCell,h,render]
    simp [E,A,B,gap,lrep,hpx,hpy,P]
  · simp [pairCell,h,render]

theorem pair_loss (g x y : Nat) :
    loss (pairCell g x y) = pairLoss (P g) g x y := by
  by_cases h : pairLoss (P g) g x y = 0 <;> simp [pairCell,h,loss]

theorem zero_short (g : Nat) (hg : 4 ≤ g) :
    ∃ xs, shortWord (3*g) = 0::xs := by
  unfold shortWord
  rw [show 3*g-3=(3*g-4)+1 by omega,List.replicate_succ]
  exact ⟨_,rfl⟩

theorem zero_long (g : Nat) (hg : 4 ≤ g) :
    ∃ xs, longWord (3*g) = 0::xs := by
  unfold longWord
  rw [show 3*g-2=(3*g-3)+1 by omega,List.replicate_succ]
  exact ⟨_,rfl⟩

theorem lrep_zero_tail (g x : Nat) (hg : 4 ≤ g) (t : List Nat) (ht : ∃ a, t=0::a) :
    ∃ a, lrep g x ++ t = 0::a := by
  cases x with
  | zero => exact ht
  | succ x =>
    obtain ⟨l,hl⟩ := zero_long g hg
    simp [lrep,repeated_succ,hl]

theorem gap_zero (g x : Nat) (hg : 4 ≤ g) :
    ∃ a, gap g x = 0::a := lrep_zero_tail g x hg _ (zero_short g hg)

def good (g : Nat) : C → Prop
  | .max => True
  | .defect (w,d) => (∃ a, w = 0::a) ∧ 1 ≤ d ∧
          (d = 1 → w = X g ∨ w = CropTable465.Y g)

theorem single_good (g x : Nat) (hg : 4 ≤ g) (hx : x < g) :
    good g (singleCell g x) := by
  have hm : 9 ≤ 2*g+1 := by omega
  have hp : g*9 ≤ P g := Nat.mul_le_mul_left _ hm
  have hs := singleton_heavy (P g) g x (by omega) hx
  exact ⟨gap_zero _ _ hg,by omega,fun hh => by omega⟩

theorem pair_good (g x y : Nat) (hg : 4 ≤ g) (hx : x+2 ≤ P g) (hy : y+2 ≤ g) :
    good g (pairCell g x y) := by
  unfold pairCell
  split
  · trivial
  · rename_i hh
    obtain ⟨a,ha⟩ := gap_zero g x hg
    refine ⟨⟨a ++ gap g y, by simp [ha]⟩,by omega,?_⟩
    intro hd
    rcases (pair_one (P g) g x y hx hy).mp hd with ⟨hx',hy'⟩ | ⟨hx',hy'⟩
    · left
      have h1 : x = P g-3 := by omega
      have h2 : y = g-2 := by omega
      simp [gap,lrep,X,B,h1,h2,P,List.append_assoc]
    · right
      have h1 : x = P g-2 := by omega
      have h2 : y = g-3 := by omega
      simp [gap,lrep,CropTable465.Y,A,Ytail,h1,h2,P,List.append_assoc]

theorem packed_render (g : Nat) (hg : 4 ≤ g) {xs N d}
    (hp : Pack (P g) g xs N d) :
    ∃ cs : List C, ∃ tail : List Nat,
      cs.length ≤ N ∧ N ≤ cs.length+1 ∧
      (cs.map loss).sum ≤ d ∧ (∀ c ∈ cs, good g c) ∧
      actual g xs ++ [0] = render g Prod.fst cs ++ 0::tail := by
  induction hp with
  | nil => exact ⟨[],[],by decide,by decide,by decide,by simp,rfl⟩
  | last x _ _ =>
    obtain ⟨t,ht⟩ := lrep_zero_tail g x hg [0] ⟨[],rfl⟩
    exact ⟨[],t,by decide,by decide,by decide,by simp,ht⟩
  | @single x xs N d hx hp ih =>
    cases xs with
    | nil =>
      cases hp
      obtain ⟨t,ht⟩ := lrep_zero_tail g x hg [0] ⟨[],rfl⟩
      exact ⟨[],t,by simp,by simp,by simp,by simp,ht⟩
    | cons y ys =>
      obtain ⟨cs,t,h1,h2,h3,hgcs,h4⟩ := ih
      refine ⟨singleCell g x::cs,t,by simpa using Nat.succ_le_succ h1,
        by simp only [List.length_cons]; omega,?_,?_,?_⟩
      · simp [singleCell,loss]; omega
      · intro c hc
        rcases List.mem_cons.mp hc with rfl | hc
        · exact single_good g x hg hx
        · exact hgcs c hc
      · change (gap g x ++ actual g (y::ys)) ++ [0] = _
        rw [List.append_assoc,h4,single_write,List.append_assoc]
  | @double x y xs N d hx hxp hy hp ih =>
    cases xs with
    | nil =>
      cases hp
      obtain ⟨t,ht⟩ := gap_zero g x hg
      refine ⟨[],t ++ lrep g y ++ [0],by simp,by simp,by simp,by simp,?_⟩
      change (gap g x ++ lrep g y) ++ [0] = _
      simp [ht,render,List.append_assoc]
    | cons z zs =>
      obtain ⟨cs,t,h1,h2,h3,hgcs,h4⟩ := ih
      refine ⟨pairCell g x y::cs,t,by simpa using Nat.succ_le_succ h1,
        by simp only [List.length_cons]; omega,?_,?_,?_⟩
      · simp only [List.map_cons,List.sum_cons,pair_loss]; omega
      · intro c hc
        rcases List.mem_cons.mp hc with rfl | hc
        · exact pair_good g x y hg hxp hy
        · exact hgcs c hc
      · change (gap g x ++ (gap g y ++ actual g (z::zs))) ++ [0] = _
        simp only [List.append_assoc]
        rw [h4,pair_write g x y hxp hy]
        simp only [List.append_assoc]

#print axioms packed_render

theorem completeSpine (g : Nat) (hg : 4 ≤ g) {xs N d}
    (hp : Pack (P g) g xs N d) :
    ∃ cs : List C, cs.length ≤ N ∧ N ≤ cs.length+1 ∧
        (cs.map loss).sum ≤ d ∧ (∀ c ∈ cs, good g c) ∧
        (repeated (E g) (split cs).1 ++ materialize g Prod.fst (split cs).2 ++ [0]) <:+:
          (actual g xs ++ [0]) := by
  obtain ⟨cs,t,h1,h2,h3,h4,h5⟩ := packed_render g hg hp
  refine ⟨cs,h1,h2,h3,h4,[],t,?_⟩
  rw [h5,write_split]
  simp [List.append_assoc]

#print axioms completeSpine
end Pack474
