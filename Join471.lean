import Literal470
set_option linter.unusedVariables false
namespace Join471
open Defect464 PeriodTable464 CropTable465 Literal470 FixedHeld447
set_option maxRecDepth 24000

def endsU (g j : Nat) :=
  repeated (longWord (3*g)) j ++ List.replicate (3*g-2) 0

theorem endShort (g j : Nat) :
    repeated (longWord (3*g)) (j+1) ++ shortWord (3*g) =
      endsU g j ++ suffixWord (3*g) := by
  rw [rep_tail]
  simp [endsU,longWord,suffixWord,List.append_assoc]

theorem bEnds (g : Nat) (h : 4 ≤ g) : B g = endsU g (g-3) ++ suffixWord (3*g) := by
  unfold B
  rw [show g-2=(g-3)+1 by omega]
  exact endShort _ _

theorem yEnds (g : Nat) (h : 4 ≤ g) : Ytail g = endsU g (g-4) ++ suffixWord (3*g) := by
  unfold Ytail
  rw [show g-3=(g-4)+1 by omega]
  exact endShort _ _

inductive Kind where
  | maximal | left | right
  deriving DecidableEq

def rawGroup (g : Nat) : Kind → List Nat
  | .maximal => E g
  | .left => X g
  | .right => Y g

theorem priorU (g : Nat) (h : 4 ≤ g) (k : Kind) :
    ∃ a, rawGroup g k = a ++ suffixWord (3*g) := by
  cases k with
  | maximal => exact ⟨A g ++ endsU g (g-3),by simp [rawGroup,E,bEnds g h,List.append_assoc]⟩
  | left =>
    refine ⟨repeated (longWord (3*g)) (g*(2*g+1)-3) ++ shortWord (3*g) ++ endsU g (g-3),?_⟩
    simp [rawGroup,X,bEnds g h,List.append_assoc]
  | right => exact ⟨A g ++ endsU g (g-4),by simp [rawGroup,Y,yEnds g h,List.append_assoc]⟩

theorem longX_context (g r e : Nat) (hg : 4 ≤ g) (prev : Kind) :
    ((suffixWord (3*g) ++ X g ++ repeated (E g) (r-1)) ++ [e]) <:+:
      (rawGroup g prev ++ X g ++ repeated (E g) (r-1) ++ [e]) := by
  obtain ⟨a,ha⟩ := priorU g hg prev
  exact ⟨a,[],by simp [ha,List.append_assoc]⟩

theorem binary_next (D e : Nat) (h : 4 ≤ D)
    (he : (longWord D).head? = some e ∨ (shortWord D).head? = some e) :
    e = 0 := by
  have hl := show D-2=(D-3)+1 by omega
  have hs := show D-3=(D-4)+1 by omega
  rcases he with he | he
  · simpa [longWord,hl,List.replicate_succ] using he.symm
  · simpa [shortWord,hs,List.replicate_succ] using he.symm

#print axioms longX_context
#print axioms binary_next


namespace Trace471
open FixedHeld447 Defect464 Literal470

def piece {α : Type} (p : List α) (held : α) (d : Nat) :=
  (List.range (p.length-d)).map fun j => p.rotate j ++ [held]

def rows {α : Type} (held : α) : List α → List Nat → List (List α)
  | _, [] => []
  | p, d::ds => piece p held d ++ rows held (advance p d) ds

theorem rows_append {α : Type} (held : α) (p : List α) (as bs : List Nat) :
    rows held p (as++bs) = rows held p as ++ rows held (walk p as) bs := by
  induction as generalizing p with
  | nil => rfl
  | cons x xs ih =>
    change piece p held x ++ rows held (advance p x) (xs++bs) =
      (piece p held x ++ rows held (advance p x) xs) ++
        rows held (walk (advance p x) xs) bs
    rw [ih,List.append_assoc]

theorem piece_mem {α : Type} (held : α) (p : List α) {j d : Nat}
    (h : j < p.length-d) : p.rotate j ++ [held] ∈ piece p held d := by
  exact List.mem_map.mpr ⟨j,List.mem_range.mpr h,rfl⟩

theorem noRepeat_of_trace {α : Type} (held : α) (p : List α) (raw : List Nat)
    (hn : (rows held p raw).Nodup) : NoRepeat p raw := by
  intro a b u e c i j hb he hi hj hEq
  have hm1 : (walk p a).rotate i ++ [held] ∈ rows held (walk p a) b := by
    cases b with
    | nil => simp at hb
    | cons u' bs =>
      have h := Option.some.inj hb
      subst u'
      apply List.mem_append_left
      exact piece_mem held _ (by rwa [walk_len])
  have hm2 : (walk (walk p a) b).rotate j ++ [held] ∈ rows held (walk (walk p a) b) (e::c) := by
    apply List.mem_append_left
    exact piece_mem held _ (by rwa [walk_len,walk_len])
  rw [he,List.append_assoc,rows_append,rows_append] at hn
  have hc := (List.nodup_append.mp (List.nodup_append.mp hn).2.1).2.2
  have hm := hc _ hm1 _ hm2
  exact hm (congrArg (· ++ [held]) hEq)

#print axioms noRepeat_of_trace
end Trace471

namespace Piece471
open FixedHeld447 Join471.Trace471

-- An ordinary door block, once its per-index spelling has been proved,
-- is exactly the trace piece rather than only a set of rotations.
theorem piece_exact {α : Type} (p : List α) (held : α) (d : Nat)
    (actual : List (List α)) (hl : actual.length = p.length-d)
    (h : ∀ j (hj : j < actual.length), actual[j] = p.rotate j ++ [held]) :
    actual = piece p held d := by
  apply List.ext_getElem (by simp [piece,hl])
  intro j hj hk
  rw [h j hj]
  simp [piece]

-- Cross the seam of mode four from the last member of a nonempty piece.
theorem fourth_after_piece {α : Type} (p : List α) (held : α) (d : Nat)
    (hd : d < p.length) :
    seam4 ((p.rotate ((p.length-d)-1) ++ [held]).rotate p.length) =
      advance p d ++ [held] := by
  rw [show p.length-d-1 = p.length-1-d by omega]
  have hp : (p.rotate (p.length-1-d)).length = p.length := by simp
  have hs := List.rotate_append_length_eq (p.rotate (p.length-1-d)) [held]
  rw [hp] at hs
  rw [hs]
  exact seam4_held held p d

#print axioms piece_exact
#print axioms fourth_after_piece
end Piece471
open Defect464 PeriodTable464 CropTable465 Literal470

theorem no_longX_after4 {α : Type} (held : α) {p : List α} {raw : List Nat}
    (h : p.length=13) (hn : (Trace471.rows held p raw).Nodup) (prev : Kind) :
    ¬ (rawGroup 4 prev ++ X 4 ++ repeated (E 4) 14 ++ [0]) <:+: raw := by
  intro hi
  exact longX4 h (Trace471.noRepeat_of_trace held p raw hn) (by decide : 0≤2)
    ((longX_context 4 15 0 (by decide) prev).trans hi)
#print axioms no_longX_after4

theorem no_longX_after5 {α : Type} (held : α) {p : List α} {raw : List Nat}
    (h : p.length=16) (hn : (Trace471.rows held p raw).Nodup) (prev : Kind) :
    ¬ (rawGroup 5 prev ++ X 5 ++ repeated (E 5) 29 ++ [0]) <:+: raw := by
  intro hi
  exact longX5 h (Trace471.noRepeat_of_trace held p raw hn) (by decide : 0≤2)
    ((longX_context 5 30 0 (by decide) prev).trans hi)
#print axioms no_longX_after5

theorem no_longX_after6 {α : Type} (held : α) {p : List α} {raw : List Nat}
    (h : p.length=19) (hn : (Trace471.rows held p raw).Nodup) (prev : Kind) :
    ¬ (rawGroup 6 prev ++ X 6 ++ repeated (E 6) 18 ++ [0]) <:+: raw := by
  intro hi
  exact longX6 h (Trace471.noRepeat_of_trace held p raw hn) (by decide : 0≤2)
    ((longX_context 6 19 0 (by decide) prev).trans hi)
#print axioms no_longX_after6

end Join471
