import PModel

/-! What a successful search says about real chains. -/
namespace Priced
open CoverToChains SuperpermLowerBounds Hunter PreimageChain IntervalBound

/-- `L` can follow the row `x`. -/
def Follows (d : Dir) : R → List R → Prop
  | _,[] => True
  | x,y::t => d.link x y ∧ Follows d y t

/-- Priced score of a row. -/
noncomputable def score (base off : Int) (s₀ : ByteArray) (x : R) : Int :=
  off + (x.entries.map (worthOf base s₀)).sum

noncomputable def total' (f : R → Int) (L : List R) : Int := (L.map f).sum

/-- A chain of rows that uses only free blocks, each at most once, and none of `O`. -/
structure Loose (s₀ : ByteArray) (O : Vtx 8 → Prop) (L : List R) : Prop where
  lens : ∀ x ∈ L, 1 ≤ x.len ∧ x.len ≤ 7
  free : ∀ x ∈ L, ∀ a ∈ x.entries, look s₀ (cls a) ≠ 0
  away : ∀ x ∈ L, ∀ a ∈ x.entries, ∀ o, O o → apart o a
  pw : (rowsEntries L).Pairwise apart

theorem Loose.tail {s₀ : ByteArray} {O : Vtx 8 → Prop} {x : R} {t : List R} (h : Loose s₀ O (x::t)) :
    Loose s₀ (fun o => o ∈ x.entries ∨ O o) t := by
  have pw := h.pw
  have e : rowsEntries (x::t) = x.entries ++ rowsEntries t := by simp [rowsEntries]
  rw [e, List.pairwise_append] at pw
  refine ⟨fun y hy => h.lens y (by simp [hy]), fun y hy => h.free y (by simp [hy]), ?_, pw.2.1⟩
  rintro y hy a ha o (ho|ho)
  · exact pw.2.2 o ho a (List.mem_flatMap.mpr ⟨y,hy,ha⟩)
  · exact h.away y (by simp [hy]) a ha o ho

/-- One row of a real chain is one step of the search. -/
theorem row_step {d : Dir} {base off z : Int} {s₀ s : ByteArray} (size : s₀.size = 5040)
    {O : Vtx 8 → Prop} (rep : Rep s₀ s O) {x : R} {t : List R} (h : Loose s₀ O (x::t)) :
    ∃ s', taken d.net base (x.len-1+1) (7*idx (d.first x)) (z+off) s =
        some (z + score base off s₀ x, s') ∧
      Rep s₀ s' (fun o => o ∈ x.entries ∨ O o) ∧
      at' d.net.lst (7*idx (d.first x) + (x.len-1)) = idx (d.last x) := by
  have sz := h.lens x (by simp)
  have pw := h.pw
  have e : rowsEntries (x::t) = x.entries ++ rowsEntries t := by simp [rowsEntries]
  rw [e, List.pairwise_append] at pw
  obtain ⟨s',a,b⟩ := taken_ok (S := d.net) (base := base) (v := z+off) (pos := 7*idx (d.first x)) size (d.ents x)
    (d.blk_ok x sz.2) rep
    (fun a ha => h.free x (by simp) a ((d.mem_ok x a).mp ha))
    (fun a ha => h.away x (by simp) a ((d.mem_ok x a).mp ha))
    ((d.perm x).symm.pairwise pw.1 (fun h k => h k.symm))
  refine ⟨s',?_,?_,d.lst_ok x sz.1 sz.2⟩
  · rw [Nat.sub_add_cancel sz.1, ← d.len_ok, a]
    have : ((d.ents x).map (worthOf base s₀)).sum = (x.entries.map (worthOf base s₀)).sum :=
      ((d.perm x).map _).sum_eq
    rw [this, score, Int.add_assoc]
  · intro v hv hO
    exact b v hv (fun o ho => hO o (ho.imp (d.mem_ok x o).mp id))

theorem next_apart {d : Dir} {x y : R} {t : List R} {s₀ : ByteArray} {O : Vtx 8 → Prop} (lx : 1 ≤ x.len)
    (h : Loose s₀ (fun o => o ∈ x.entries ∨ O o) (y::t)) : apart (d.last x) (d.first y) :=
  h.away y (by simp) _ (d.first_mem y (h.lens y (by simp)).1) _ (Or.inl (d.last_mem x lx))

theorem gap_walk {d : Dir} {base off G : Int} {s₀ : ByteArray} (size : s₀.size = 5040)
    (L : List R) {n : Nat} {x : R} {z : Int} {s : ByteArray} {O : Vtx 8 → Prop} (lx : 1 ≤ x.len)
    (ok : bad (run d.net base off (fun _ _ _ => ()) (gapD G) n (idx (d.last x)) z () s) = false)
    (rep : Rep s₀ s (fun o => o ∈ x.entries ∨ O o)) (h : Loose s₀ (fun o => o ∈ x.entries ∨ O o) L)
    (fo : Follows d x L) (pos : ∀ a b, L = a ++ b → a ≠ [] → 0 < z + total' (score base off s₀) a)
    (hz : z ≤ G) : z + total' (score base off s₀) L ≤ G := by
  induction L generalizing n x z s O with
  | nil => simpa [total'] using hz
  | cons y t ih =>
    cases n with
    | zero => simp [run, bad] at ok
    | succ n =>
      obtain ⟨j,hj,e⟩ := d.suc_ok x y fo.1 (next_apart lx h)
      obtain ⟨s',a,r,l⟩ := row_step (d := d) (base := base) (off := off) (z := z) size rep h
      have sz := h.lens y (by simp)
      have st := (run_returns ok).2 n rfl j hj (y.len-1) (by omega) _ s' (by rw [e]; exact a)
      have p1 := pos [y] t rfl (by simp)
      simp only [total', List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Int.add_zero] at p1
      rw [e, l] at st
      unfold gapD at st
      rw [if_neg (by omega)] at st
      by_cases big : G < z + score base off s₀ y
      · rw [if_pos big] at st; exact st.elim
      · rw [if_neg big] at st
        have := ih (O := fun o => o ∈ x.entries ∨ O o) sz.1 st r h.tail fo.2
          (by
            intro a b hab ne
            have := pos (y::a) b (by rw [hab]; rfl) (by simp)
            simpa [total', Int.add_assoc] using this)
          (by omega)
        simpa [total', Int.add_assoc] using this

theorem gap_all {d : Dir} {base off G : Int} {s₀ : ByteArray} (size : s₀.size = 5040) (hG : 0 ≤ G)
    {n : Nat} (ok : bad (gapScan d.net base off G bk.words.size n s₀) = false)
    {L : List R} (h : Loose s₀ (fun _ => False) L)
    (fo : ∀ y t, L = y::t → Follows d y t)
    (pos : ∀ a b, L = a ++ b → a ≠ [] → 0 < total' (score base off s₀) a) :
    total' (score base off s₀) L ≤ G := by
  cases L with
  | nil => simpa [total'] using hG
  | cons y t =>
    have sz := h.lens y (by simp)
    have g := (sweep_ok (fun y s h => (body_ok h).1) ok).2 _ (code_idx (d.first y)).2
    obtain ⟨s',a,r,l⟩ := row_step (d := d) (base := base) (off := off) (z := 0) size
      (s := s₀) (O := fun _ => False) (fun _ _ _ => rfl) h
    have st := (body_ok g).2 (y.len-1) (by omega) _ s' a
    have p1 := pos [y] t rfl (by simp)
    simp only [total', List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Int.add_zero] at p1
    rw [l] at st
    unfold gapD at st
    rw [Int.zero_add] at st
    rw [if_neg (by omega)] at st
    by_cases big : G < score base off s₀ y
    · rw [if_pos big] at st; exact st.elim
    · rw [if_neg big] at st
      have := gap_walk (O := fun _ => False) size t sz.1 st r h.tail (fo y t rfl)
        (by
          intro a b hab ne
          have := pos (y::a) b (by rw [hab]; rfl) (by simp)
          simpa [total'] using this)
        (by omega)
      simpa [total'] using this

theorem side_walk {d : Dir} {base off G lim a₀ b₀ : Int} {down : Bool} {s₀ : ByteArray} (size : s₀.size = 5040)
    (L : List R) {n : Nat} {x : R} {z u : Int} {s : ByteArray} {O : Vtx 8 → Prop} (lx : 1 ≤ x.len)
    (ok : bad (run d.net base off (fun u _ k => u + a₀ - b₀ * (k:Int)) (sideD G lim down) n (idx (d.last x)) z u s) = false)
    (rep : Rep s₀ s (fun o => o ∈ x.entries ∨ O o)) (h : Loose s₀ (fun o => o ∈ x.entries ∨ O o) L)
    (fo : Follows d x L)
    (low : down = true → ∀ a b, L = a ++ b → a ≠ [] → u + total' (fun x => a₀ - b₀ * (7 - (x.len:Int))) a ≤ 0)
    (rest : ∀ a b, L = a ++ b → total' (score base off s₀) b ≤ G)
    (hz : z ≤ lim) : z + total' (score base off s₀) L ≤ lim := by
  induction L generalizing n x z u s O with
  | nil => simpa [total'] using hz
  | cons y t ih =>
    cases n with
    | zero => simp [run, bad] at ok
    | succ n =>
      obtain ⟨j,hj,e⟩ := d.suc_ok x y fo.1 (next_apart lx h)
      obtain ⟨s',a,r,l⟩ := row_step (d := d) (base := base) (off := off) (z := z) size rep h
      have sz := h.lens y (by simp)
      have st := (run_returns ok).2 n rfl j hj (y.len-1) (by omega) _ s' (by rw [e]; exact a)
      rw [e, l] at st
      have hk : ((6 - (y.len-1) : Nat) : Int) = 7 - (y.len:Int) := by omega
      unfold sideD at st
      rw [hk] at st
      have nd : (down && decide (0 < u + a₀ - b₀ * (7 - (y.len:Int)))) = false := by
        cases down with
        | false => rfl
        | true =>
          have := low rfl [y] t rfl (by simp)
          simp only [total', List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Int.add_zero] at this
          simp only [Bool.true_and, decide_eq_false_iff_not]
          omega
      rw [nd] at st
      simp only [Bool.false_eq_true, if_false] at st
      have tl := rest [y] t rfl
      have cons : total' (score base off s₀) (y::t) = score base off s₀ y + total' (score base off s₀) t := by
        simp [total']
      by_cases big : lim < z + score base off s₀ y
      · rw [if_pos big] at st; exact st.elim
      · rw [if_neg big] at st
        by_cases small : z + score base off s₀ y + G ≤ lim
        · rw [cons]; omega
        · rw [if_neg small] at st
          have := ih (O := fun o => o ∈ x.entries ∨ O o) sz.1 st r h.tail fo.2
            (by
              intro hd a b hab ne
              have := low hd (y::a) b (by rw [hab]; rfl) (by simp)
              simp only [total', List.map_cons, List.sum_cons] at this ⊢
              omega)
            (by intro a b hab; exact rest (y::a) b (by rw [hab]; rfl))
            (by omega)
          rw [cons]; omega

end Priced
