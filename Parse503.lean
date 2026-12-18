import Gap502

namespace Parse503
open Defect464 Gap502 Pack474

def parse : List Bool → List Nat × Nat
  | [] => ([],0)
  | false::rs => let (xs,t) := parse rs; (0::xs,t)
  | true::rs =>
    let (xs,t) := parse rs
    match xs with
    | [] => ([],t+1)
    | x::xs => ((x+1)::xs,t)

def build (xs : List Nat) (t : Nat) : List Bool :=
  xs.flatMap (fun x => List.replicate x true ++ [false]) ++ List.replicate t true

theorem build_parse (bs : List Bool) : build (parse bs).1 (parse bs).2 = bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    cases h : parse bs with
    | mk ys r =>
      rw [h] at ih
      cases b
      · simpa [parse,h,build] using congrArg (false :: ·) ih
      · cases ys with
        | nil => simpa [parse,h,build,List.replicate_succ] using congrArg (true :: ·) ih
        | cons y ys => simpa [parse,h,build,List.replicate_succ,List.append_assoc] using congrArg (true :: ·) ih

def letter (g : Nat) (b : Bool) := if b then longWord (3*g) else shortWord (3*g)

def render (g : Nat) (xs : List Nat) (t : Nat) :=
  xs.flatMap (gap g) ++ lrep g t

theorem render_build (g : Nat) (xs : List Nat) (t : Nat) :
    (build xs t).flatMap (letter g) = render g xs t := by
  have rep (x : Nat) : (List.replicate x true).flatMap (letter g) = lrep g x := by
    induction x with
    | zero => rfl
    | succ x ih => simp [List.replicate_succ,lrep,repeated_succ,letter,ih]
  induction xs with
  | nil => simpa [build,render] using rep t
  | cons x xs ih =>
    simpa [build,render,gap,rep,letter,List.append_assoc] using congrArg (gap g x ++ ·) ih

theorem encode_macro (g : Nat) (ms : List Pair497.Macro) :
    ms.flatMap (Binary501.binaryWord g) =
       render g (parse (ms.map fun x => decide (x.1 = 3*g-2))).1
         (parse (ms.map fun x => decide (x.1 = 3*g-2))).2 := by
  let bs := ms.map fun x => decide (x.1 = 3*g-2)
  have hb : ms.flatMap (Binary501.binaryWord g) = bs.flatMap (letter g) := by
    simp [bs,List.flatMap_map,letter]; rfl
  rw [hb,← render_build,build_parse]

theorem lrep_add (g x y : Nat) : lrep g (x+y) = lrep g x ++ lrep g y := by
  simp only [lrep,repeated,List.replicate_add,List.flatten_append]

theorem short_zero (g : Nat) (hg : 3 ≤ g) : ∃ v, shortWord (3*g) = 0::v := by
  have hD : 3*g-3 = (3*g-4)+1 := by omega
  exact ⟨List.replicate (3*g-4) 0 ++ [2],by simp [shortWord,hD,List.replicate_succ]⟩

theorem render_head_zero (g : Nat) (hg : 3 ≤ g) (xs : List Nat) (t : Nat) :
    ∃ v, render g xs t ++ [0] = 0::v := by
  have hl (x : Nat) (s : List Nat) (h : ∃ v, s = 0::v) :
      ∃ v, lrep g x ++ s = 0::v := by
    cases x with
    | zero => simpa [lrep,repeated] using h
    | succ x =>
      obtain ⟨v,hv⟩ : ∃ v, longWord (3*g) = 0::v := by
        unfold longWord
        rw [show 3*g-2=(3*g-3)+1 by omega,List.replicate_succ]
        exact ⟨_,rfl⟩
      exact ⟨v ++ lrep g x ++ s,by simp [lrep,repeated_succ,hv,List.append_assoc]⟩
  cases xs with
  | nil => simpa [render] using hl t [0] ⟨[],rfl⟩
  | cons x xs =>
    obtain ⟨v,hv⟩ := short_zero g hg
    have hh : ∃ w, shortWord (3*g) ++ (render g xs t ++ [0]) = 0::w :=
      ⟨v ++ (render g xs t ++ [0]),by simp [hv]⟩
    simpa [render,gap,List.append_assoc] using hl x _ hh

theorem pure_leading {α : Type} {p : List α} {raw a : List Nat}
    (g x : Nat) (xs : List Nat) (t : Nat) (hg : 3 ≤ g) (hp : p.length = 3*g+1)
    (hn : Literal470.NoRepeat p raw)
    (eq : raw = a ++ render g (x::xs) t ++ [0]) :
    x < P g := by
  by_contra! hx
  have he : x = P g+(x-P g) := by omega
  obtain ⟨b,hb⟩ := render_head_zero g hg ((x-P g)::xs) t
  apply pure_cap hg hp (show 0 ≤ 2 by decide) hn
  calc
    raw = a ++ lrep g x ++ shortWord (3*g) ++ render g xs t ++ [0] := by
      simpa [render,gap,List.append_assoc] using eq
    _ = a ++ repeated (longWord (3*g)) (P g) ++ 0::b := by
      conv_lhs => rw [he,lrep_add]
      have hh : lrep g (x-P g) ++ shortWord (3*g) ++ render g xs t ++ [0] = 0::b := by
        simpa [render,gap,List.append_assoc] using hb
      simpa only [List.append_assoc,lrep] using congrArg (fun ys => a ++ lrep g (P g) ++ ys) hh

theorem interior_leading {α : Type} {p : List α} {raw a : List Nat}
    (g x : Nat) (xs : List Nat) (t : Nat) (hg : 3 ≤ g) (hp : p.length = 3*g+1)
    (hn : Literal470.NoRepeat p raw)
    (eq : raw = a ++ [2] ++ shortWord (3*g) ++ render g (x::xs) t ++ [0]) :
    x < P g-1 := by
  by_contra! hx
  let k := P g-1
  have he : x = k+(x-k) := by dsimp [k]; omega
  obtain ⟨b,hb⟩ := render_head_zero g hg ((x-k)::xs) t
  apply interior_cap hg hp (show 0 ≤ 2 by decide) hn
  calc
    raw = a ++ [2] ++ shortWord (3*g) ++ lrep g x ++ shortWord (3*g) ++ render g xs t ++ [0] := by
      simpa [render,gap,List.append_assoc] using eq
    _ = a ++ ([2] ++ shortWord (3*g) ++ repeated (longWord (3*g)) (P g-1)) ++ 0::b := by
      conv_lhs => rw [he,lrep_add]
      have hh : lrep g (x-k) ++ shortWord (3*g) ++ render g xs t ++ [0] = 0::b := by
        simpa [render,gap,List.append_assoc] using hb
      simpa [List.append_assoc,lrep,k] using hh

theorem directional_leading {α : Type} {p : List α} {raw a : List Nat}
    (g x y : Nat) (xs : List Nat) (t : Nat) (hg : 3 ≤ g) (hp : p.length = 3*g+1)
    (hn : Literal470.NoRepeat p raw)
    (eq : raw = a ++ render g (x::y::xs) t ++ [0])
    (hx : g ≤ x) : y+2 ≤ g := by
  by_contra! hy
  let r := y-(g-1)
  have hx' : x = (x-g)+g := by omega
  have hy' : y = (g-1)+r := by dsimp [r]; omega
  have ht : ∃ e b, e ≤ 2 ∧ lrep g r ++ shortWord (3*g) ++ render g xs t ++ [0] =
      List.replicate (3*g-3) 0 ++ e::b := by
    cases hr : r with
    | zero =>
      refine ⟨2,render g xs t ++ [0],by decide,?_⟩
      simp [hr,lrep,repeated,shortWord,List.append_assoc]
    | succ v =>
      refine ⟨0,[2] ++ lrep g v ++ shortWord (3*g) ++ render g xs t ++ [0],by decide,?_⟩
      simp [hr,lrep,repeated_succ,longWord,List.append_assoc,
        show 3*g-2 = (3*g-3)+1 by omega,List.replicate_succ']
  obtain ⟨e,b,he,ht⟩ := ht
  apply directional_crop hg hp he hn (pre := a ++ lrep g (x-g)) (post := b)
  calc
    raw = (a ++ lrep g (x-g)) ++ lrep g g ++ shortWord (3*g) ++ lrep g (g-1) ++
        (lrep g r ++ shortWord (3*g) ++ render g xs t ++ [0]) := by
      calc
        raw = a ++ lrep g x ++ shortWord (3*g) ++ lrep g y ++ shortWord (3*g) ++ render g xs t ++ [0] := by
          simpa [render,gap,List.append_assoc] using eq
        _ = _ := by
          conv_lhs => rw [hx',hy',lrep_add,lrep_add]
          simp only [List.append_assoc]
    _ = _ := by
      rw [ht]
      simp [Crop450.rawCrop,Crop450.longRaw,Crop450.shortRaw,lrep,repeated,longWord,shortWord,List.append_assoc]

theorem pure_trailing {α : Type} {p : List α} {raw a : List Nat}
    (g t : Nat) (hg : 3 ≤ g) (hp : p.length = 3*g+1)
    (hn : Literal470.NoRepeat p raw)
    (eq : raw = a ++ lrep g t ++ [0]) :
    t < P g := by
  by_contra! ht
  have hh : t = P g+(t-P g) := by omega
  obtain ⟨b,hb⟩ := render_head_zero g hg [] (t-P g)
  have hc : lrep g (t-P g) ++ [0] = 0::b := by simpa [render] using hb
  apply pure_cap hg hp (show 0 ≤ 2 by decide) hn
  calc
    raw = a ++ lrep g t ++ [0] := eq
    _ = a ++ repeated (longWord (3*g)) (P g) ++ 0::b := by
      conv_lhs => rw [hh,lrep_add]
      simpa only [List.append_assoc,lrep] using
        congrArg (fun ys => a ++ lrep g (P g) ++ ys) hc

def Directional (g : Nat) : List Nat → Prop
  | [] | [_] => True
  | x::y::xs => (g ≤ x → y+2 ≤ g) ∧ Directional g (y::xs)

theorem all_gap_caps {α : Type} {p : List α} {raw : List Nat}
    (g : Nat) (xs : List Nat) (t : Nat) (a : List Nat)
    (hg : 3 ≤ g) (hp : p.length = 3*g+1) (hn : Literal470.NoRepeat p raw)
    (eq : raw = a ++ render g xs t ++ [0]) :
    (∀ x ∈ xs, x < P g) ∧ t < P g ∧ Directional g xs := by
  induction xs generalizing a with
  | nil =>
    exact ⟨by simp,pure_trailing g t hg hp hn (by simpa [render] using eq),trivial⟩
  | cons x xs ih =>
    have eq' : raw = (a ++ gap g x) ++ render g xs t ++ [0] := by
      simpa [render,List.append_assoc] using eq
    obtain ⟨h1,h2,h3⟩ := ih _ eq'
    refine ⟨?_,h2,?_⟩
    · intro y hy
      rcases List.mem_cons.mp hy with rfl|hy
      · exact pure_leading g _ xs t hg hp hn eq
      · exact h1 y hy
    · cases xs with
      | nil => trivial
      | cons y ys => exact ⟨directional_leading g x y ys t hg hp hn eq,h3⟩

#print axioms all_gap_caps
#print axioms pure_trailing
#print axioms directional_leading
#print axioms pure_leading
#print axioms interior_leading
#print axioms encode_macro
#print axioms render_head_zero
end Parse503
