import Caps476
namespace Local477
open Join471 PeriodTable464 Defect464 CropTable465 Spine473 Caps476

abbrev Record := (List Nat × Nat) × Nat

theorem peel (g i : Nat) (w v : List Nat)
    (hw : w = X g ∨ w = Y g) :
    ∃ k : Kind, (rawGroup g k ++ v) <:+: (w ++ repeated (E g) i ++ v) := by
  cases i with
  | zero =>
    rcases hw with h|h
    · exact ⟨.left, by subst w; simp [rawGroup,repeated]⟩
    · exact ⟨.right, by subst w; simp [rawGroup,repeated]⟩
  | succ i =>
    refine ⟨.maximal,w ++ repeated (E g) i,[],?_⟩
    simp [Literal470.rep_tail,rawGroup,List.append_assoc]

theorem adjacent_cap (g r : Nat) (hg : 4 ≤ g) (raw w v : List Nat) (i j : Nat)
    (hY : ¬ (Y g ++ repeated (E g) (r-1)) <:+: raw)
    (hX : ∀ k : Kind, ¬ (rawGroup g k ++ X g ++ repeated (E g) (r-1) ++ [0]) <:+: raw)
    (hw : w = X g ∨ w = Y g) (hv : v = X g ∨ v = Y g)
    (hf : (w ++ repeated (E g) i ++ v ++ repeated (E g) j ++ [0]) <:+: raw) :
    j+1 < r := by
  rcases hv with h|h
  · subst v
    obtain ⟨k,hk⟩ := peel g i w (X g ++ repeated (E g) j ++ [0]) hw
    exact rightX_cap g r j hg (rawGroup g k) raw (hX k)
      ((by simpa only [List.append_assoc] using hk :
        (rawGroup g k ++ X g ++ repeated (E g) j ++ [0]) <:+: _).trans hf)
  · subst v
    apply leftY_cap g r j raw hY
    exact (show (Y g ++ repeated (E g) j) <:+:
      (w ++ repeated (E g) i ++ Y g ++ repeated (E g) j ++ [0]) from
      ⟨w ++ repeated (E g) i,[0],by simp [List.append_assoc]⟩).trans hf

theorem cell_adjacent (g r : Nat) (hg : 4 ≤ g) (raw : List Nat)
    (hY : ¬ (Y g ++ repeated (E g) (r-1)) <:+: raw)
    (hX : ∀ k : Kind, ¬ (rawGroup g k ++ X g ++ repeated (E g) (r-1) ++ [0]) <:+: raw)
    (cs : List Pack474.C) (hcs : ∀ c ∈ cs, Pack474.good g c)
    (hf : (repeated (E g) (split cs).1 ++ materialize g Prod.fst (split cs).2 ++ [0]) <:+: raw)
    (a b : List Record) (w v : List Nat) (i j : Nat)
    (hs : (split cs).2 = a ++ ((w,1),i)::((v,1),j)::b) : j+1 < r := by
  have hz : ∀ z t, (z,t) ∈ (split cs).2 → ∃ tail, z.1 = 0::tail := fun z t h =>
    (hcs (.defect z) (record_member h)).1
  have hw := (hcs (.defect (w,1)) (record_member (show ((w,1),i) ∈ (split cs).2 by rw [hs]; simp))).2.2 rfl
  have hv := (hcs (.defect (v,1)) (record_member (show ((v,1),j) ∈ (split cs).2 by rw [hs]; simp))).2.2 rfl
  have ht : ∃ t, materialize g Prod.fst b ++ [0] = 0::t := by
    cases b with
    | nil => exact ⟨[],rfl⟩
    | cons q qs =>
      have hq : (q.1,q.2) ∈ (split cs).2 := by rw [hs]; cases q; simp
      obtain ⟨t,ht⟩ := hz q.1 q.2 hq
      simp [materialize,atom,ht,List.append_assoc,List.cons_append]
  obtain ⟨t,ht⟩ := ht
  apply adjacent_cap g r hg raw w v i j hY hX hw hv
  apply List.IsInfix.trans _ hf
  refine ⟨repeated (E g) (split cs).1 ++ materialize g Prod.fst a,t,?_⟩
  rw [hs]
  simp [materialize,atom,List.flatMap_append,List.append_assoc] at ht ⊢
  rw [ht]

#print axioms cell_adjacent
theorem packed5 {α : Type} (held : α) {p : List α} {raw xs : List Nat} {N d : Nat}
    (hp : p.length=16) (hn : (Trace471.rows held p raw).Nodup)
    (hraw : (Pack474.actual 5 xs ++ [0]) <:+: raw)
    (hpack : Partition467.Pack (Pack474.P 5) 5 xs N d) :
    ∃ cs : List Pack474.C, cs.length ≤ N ∧ N ≤ cs.length+1 ∧
      (cs.map Pack474.loss).sum ≤ d ∧ (∀ c ∈ cs, Pack474.good 5 c) ∧
      (split cs).1 < 30 ∧ (∀ z j, (z,j) ∈ (split cs).2 → j < 30) ∧
      ∀ (a b : List Record) w v i j,
        (split cs).2 = a ++ ((w,1),i)::((v,1),j)::b → j+1 < 30 := by
  obtain ⟨cs,h1,h2,h3,h4,h5⟩ := Pack474.completeSpine 5 (by decide) hpack
  have hz := Trace471.noRepeat_of_trace held p raw hn
  have hf := h5.trans hraw
  obtain ⟨h6,h7⟩ := cell_caps 5 30 (by decide) raw
    (Literal470.pure5 hp hz (by decide : 0≤2)) cs h4 hf
  exact ⟨cs,h1,h2,h3,h4,h6,h7,cell_adjacent 5 30 (by decide) raw
    (Literal470.no_Y_overlong5 hp hz) (no_longX_after5 held hp hn) cs h4 hf⟩
#print axioms packed5

theorem packed6 {α : Type} (held : α) {p : List α} {raw xs : List Nat} {N d : Nat}
    (hp : p.length=19) (hn : (Trace471.rows held p raw).Nodup)
    (hraw : (Pack474.actual 6 xs ++ [0]) <:+: raw)
    (hpack : Partition467.Pack (Pack474.P 6) 6 xs N d) :
    ∃ cs : List Pack474.C, cs.length ≤ N ∧ N ≤ cs.length+1 ∧
      (cs.map Pack474.loss).sum ≤ d ∧ (∀ c ∈ cs, Pack474.good 6 c) ∧
      (split cs).1 < 19 ∧ (∀ z j, (z,j) ∈ (split cs).2 → j < 19) ∧
      ∀ (a b : List Record) w v i j,
        (split cs).2 = a ++ ((w,1),i)::((v,1),j)::b → j+1 < 19 := by
  obtain ⟨cs,h1,h2,h3,h4,h5⟩ := Pack474.completeSpine 6 (by decide) hpack
  have hz := Trace471.noRepeat_of_trace held p raw hn
  have hf := h5.trans hraw
  obtain ⟨h6,h7⟩ := cell_caps 6 19 (by decide) raw
    (Literal470.pure6 hp hz (by decide : 0≤2)) cs h4 hf
  exact ⟨cs,h1,h2,h3,h4,h6,h7,cell_adjacent 6 19 (by decide) raw
    (Literal470.no_Y_overlong6 hp hz) (no_longX_after6 held hp hn) cs h4 hf⟩
#print axioms packed6

end Local477
