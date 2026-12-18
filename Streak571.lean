import Saturation571
import Price570
namespace Streak571
open Saturation571
open Gap560 (NoDoubleHigh)
open Price570 (pairs NR)

def orient (a b : Nat) (w : List Bool) : List Nat :=
  (w.map (fun t => if t then [a,b] else [b,a])).flatten

theorem orient_append (a b : Nat) (x y : List Bool) :
    orient a b (x++y)=orient a b x++orient a b y := by simp [orient]
theorem orient_rep (a b q : Nat) (t : Bool) :
    orient a b (List.replicate q t) = if t then tiles a b q else tiles b a q := by
  cases t <;> simp [orient,tiles,List.map_replicate]

theorem low_tail (a x : Nat) (g : List Nat) (h : NoDoubleHigh a (x::g)) :
    NoDoubleHigh a g := by cases g with | nil => trivial | cons => exact h.2

theorem orient_nr (a b : Nat) (hab : a<b) (w : List Bool) (z : List Nat)
    (lc : NoDoubleHigh a (orient a b w ++ z)) : NR w := by
  induction w with
  | nil => trivial
  | cons t ts ih =>
    cases ts with
    | nil => trivial
    | cons u us =>
      have h : (t=false ∨ u=true) := by
        cases t <;> cases u <;> simp
        change NoDoubleHigh a (a::b::b::a::(orient a b us ++ z)) at lc
        have he : b≤a ∨ b≤a := lc.2.1
        omega
      have hh : NoDoubleHigh a (orient a b (u::us) ++ z) := by
        cases t
        · exact low_tail a a _ (low_tail a b _ lc)
        · exact low_tail a b _ (low_tail a a _ lc)
      exact ⟨h,ih hh⟩

theorem satPrefix (a b : Nat) (g : List Nat) (q : Nat) (z : List Nat)
    (h : pairs g = List.replicate q (a+b) ++ z)
    (cap : ∀ k∈g,k≤b) (lc : NoDoubleHigh a g) :
    ∃ w tail, w.length=q ∧ g=orient a b w++tail := by
  induction q generalizing g with
  | zero => exact ⟨[],g,rfl,rfl⟩
  | succ q ih =>
    match g with
    | [] => simp [pairs,List.replicate_succ] at h
    | [x] => simp [pairs,List.replicate_succ] at h
    | x::y::g =>
      simp only [pairs,List.replicate_succ,List.cons_append,List.cons.injEq] at h
      obtain ⟨hs,hr⟩ := h
      have hx := cap x (by simp)
      have hy := cap y (by simp)
      have hd : x≤a ∨ y≤a := lc.1
      obtain ⟨w,tail,hl,he⟩ := ih g hr (fun k hk => cap k (by simp [hk]))
        (low_tail a y _ (low_tail a x _ lc))
      rcases hd with h|h
      · have ex : x=a := by omega
        have ey : y=b := by omega
        exact ⟨true::w,tail,by simp [hl],by simpa [ex,ey,orient] using congrArg (fun z => a::b::z) he⟩
      · have ex : x=b := by omega
        have ey : y=a := by omega
        exact ⟨false::w,tail,by simp [hl],by simpa [ex,ey,orient] using congrArg (fun z => b::a::z) he⟩

theorem liftInfix (a b : Nat) (g : List Nat) (q : Nat) (pre z : List Nat)
    (h : pairs g = pre ++ List.replicate q (a+b) ++ z)
    (cap : ∀ k∈g,k≤b) (lc : NoDoubleHigh a g) :
    ∃ w l tail, w.length=q ∧ g=l++orient a b w++tail ∧ l.length=2*pre.length := by
  induction pre generalizing g with
  | nil =>
    obtain ⟨w,tail,hl,he⟩ := satPrefix a b g q z (by simpa using h) cap lc
    exact ⟨w,[],tail,hl,by simpa using he,by simp⟩
  | cons v pre ih =>
    match g with
    | [] => simp [pairs] at h
    | [x] => simp [pairs] at h
    | x::y::g =>
      simp only [pairs,List.cons_append,List.cons.injEq] at h
      obtain ⟨w,l,tail,hl,he,hL⟩ := ih g h.2 (fun k hk => cap k (by simp [hk]))
        (low_tail a y _ (low_tail a x _ lc))
      exact ⟨w,x::y::l,tail,hl,by rw [List.cons_append,List.cons_append,List.cons_append,List.cons_append,←he],
        by simp [hL]; omega⟩

theorem sameOrient (a b R : Nat) (hab : a<b) (w : List Bool) (z : List Nat)
    (hl : 2*R+1≤w.length) (nr : NoDoubleHigh a (orient a b w++z)) :
    tiles a b (R+1) <:+: orient a b w ∨ tiles b a (R+1) <:+: orient a b w := by
  have lift (t : Bool) (h : List.replicate (R+1) t <:+: w) :
      (if t then tiles a b (R+1) else tiles b a (R+1)) <:+: orient a b w := by
    obtain ⟨p,s,e⟩ := h
    exact ⟨orient a b p,orient a b s,by rw [←orient_rep,←orient_append,←orient_append,e]⟩
  rcases Price570.long_orient R w (orient_nr a b hab w z nr) hl with h|h
  · exact Or.inr (by simpa using lift false h)
  · exact Or.inl (by simpa using lift true h)

theorem saturation (a b R : Nat) (hab : a<b) (g : List Nat)
    (cap : ∀ k∈g,k≤b) (lc : NoDoubleHigh a g)
    (hs : List.replicate (2*R+1) (a+b) <:+: pairs g) :
    tiles a b (R+1) <:+: g ∨ tiles b a (R+1) <:+: g := by
  obtain ⟨p,s,e⟩ := hs
  obtain ⟨w,l,tail,hl,he,_⟩ := liftInfix a b g (2*R+1) p s e.symm cap lc
  have sub : orient a b w++tail <:+: g := ⟨l,[],by simp [he,List.append_assoc]⟩
  have le : ∀ {x y : List Nat}, y <:+: x → NoDoubleHigh a x → NoDoubleHigh a y := by
    intro x y f h
    obtain ⟨p,s,hp⟩ := f
    rw [←hp] at h
    clear hp
    have h' : NoDoubleHigh a (y++s) := by
      induction p with
      | nil => exact h
      | cons k p ih => exact ih (low_tail a k _ h)
    clear h
    induction y with
    | nil => trivial
    | cons k y ih =>
      cases y with
      | nil => trivial
      | cons j y => exact ⟨h'.1,ih h'.2⟩
  have bnd := sameOrient a b R hab w tail (by omega) (le sub lc)
  have f : orient a b w <:+: g := ⟨l,tail,he.symm⟩
  exact bnd.imp (·.trans f) (·.trans f)

#print axioms saturation
end Streak571
