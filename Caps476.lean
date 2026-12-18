import Pack474
namespace Caps476
open PeriodTable464 Defect464 CropTable465 Spine473
set_option maxHeartbeats 2000000

theorem factor_middle {α : Type} (pre mid post : List α) :
    mid <:+: (pre ++ mid ++ post) := ⟨pre,post,rfl⟩

theorem rep_add (w : List Nat) (i j : Nat) :
    repeated w (i+j) = repeated w i ++ repeated w j := by
  simp only [repeated,List.replicate_add,List.flatten_append]

-- Every complete maximal group starts with a raw zero.
theorem max_zero (g : Nat) (hg : 4 ≤ g) : ∃ t, E g = 0::t := by
  have hp : 4 ≤ g*(2*g+1) := le_trans hg (Nat.le_mul_of_pos_right _ (by omega))
  obtain ⟨t,ht⟩ := Pack474.zero_long g hg
  unfold E A
  rw [show g*(2*g+1)-2 = (g*(2*g+1)-3)+1 by omega,
      repeated_succ,ht]
  simp [List.cons_append]

-- In a present run of at least r copies, select the first r and the
-- next digit, either from another copy or from the actual following row.
theorem period_factor (g r m : Nat) (hg : 4 ≤ g) (hm : r ≤ m) :
    (repeated (E g) r ++ [0]) <:+: (repeated (E g) m ++ [0]) := by
  obtain ⟨t,ht⟩ : ∃ t, repeated (E g) (m-r) ++ [0] = 0::t := by
    cases h : m-r with
    | zero => exact ⟨[],rfl⟩
    | succ k =>
      obtain ⟨a,ha⟩ := max_zero g hg
      rw [repeated_succ,ha]
      simp [List.cons_append]
  refine ⟨[],t,?_⟩
  conv_rhs => rw [show m = r+(m-r) by omega, rep_add]
  simp [List.append_assoc,ht]

theorem pure_cap (g r m : Nat) (hg : 4 ≤ g) (raw : List Nat)
    (hno : ¬ (repeated (E g) r ++ [0]) <:+: raw)
    (hf : (repeated (E g) m ++ [0]) <:+: raw) : m < r := by
  by_contra! hm
  exact hno ((period_factor g r m hg hm).trans hf)

theorem record_period (g r : Nat) (hg : 4 ≤ g)
    (code : α → List Nat) (hz : ∀ z, ∃ tail, code z = 0::tail)
    (raw : List Nat) (lead : Nat) (as bs : List (α × Nat)) (z : α) (j : Nat)
    (hf : (repeated (E g) lead ++ materialize g code (as++(z,j)::bs) ++ [0]) <:+: raw)
    (hno : ¬ (repeated (E g) r ++ [0]) <:+: raw) : j < r := by
  have hscope : (materialize g code [(z,j)] ++ [0]) <:+: raw :=
    (suffix_context g code as [(z,j)] bs lead hz).trans (by simpa using hf)
  have hh : (repeated (E g) j ++ [0]) <:+: raw := by
    apply List.IsInfix.trans _ hscope
    have h := factor_middle (code z) (repeated (E g) j ++ [0]) []
    simpa [materialize,atom,List.append_assoc] using h
  exact pure_cap g r j hg raw hno hh

theorem leftY_cap (g r j : Nat) (raw : List Nat)
    (hno : ¬ (Y g ++ repeated (E g) (r-1)) <:+: raw)
    (hf : (Y g ++ repeated (E g) j) <:+: raw) : j+1 < r := by
  by_contra! hh
  have hc : r-1 ≤ j := by omega
  apply hno
  apply List.IsInfix.trans _ hf
  refine ⟨[],repeated (E g) (j-(r-1)),?_⟩
  conv_rhs => rw [show j = (r-1)+(j-(r-1)) by omega,rep_add]
  simp [List.append_assoc]

theorem rightX_cap (g r j : Nat) (hg : 4 ≤ g) (pre raw : List Nat)
    (hno : ¬ (pre ++ X g ++ repeated (E g) (r-1) ++ [0]) <:+: raw)
    (hf : (pre ++ X g ++ repeated (E g) j ++ [0]) <:+: raw) : j+1 < r := by
  by_contra! hh
  have hc : r-1 ≤ j := by omega
  obtain ⟨t,ht⟩ : ∃ t, repeated (E g) (j-(r-1)) ++ [0] = 0::t := by
    cases h : j-(r-1) with
    | zero => exact ⟨[],rfl⟩
    | succ k =>
      obtain ⟨a,ha⟩ := max_zero g hg
      rw [repeated_succ,ha]
      simp [List.cons_append]
  apply hno
  apply List.IsInfix.trans _ hf
  refine ⟨[],t,?_⟩
  conv_rhs => rw [show j = (r-1)+(j-(r-1)) by omega,rep_add]
  simp [List.append_assoc,ht]

#print axioms period_factor
#print axioms record_period
#print axioms leftY_cap
#print axioms rightX_cap

theorem record_member {α : Type} {cs : List (Cell α)} {z : α} {j : Nat}
    (h : (z,j) ∈ (split cs).2) : Cell.defect z ∈ cs := by
  rw [← rebuild cs]
  apply List.mem_append_right
  apply List.mem_flatMap.mpr
  exact ⟨(z,j),h,by simp⟩

theorem leading_factor (g l : Nat) (code : α → List Nat) (zs : List (α × Nat))
    (hz : ∀ z j, (z,j) ∈ zs → ∃ tail, code z = 0::tail) :
    (repeated (E g) l ++ [0]) <:+: (repeated (E g) l ++ materialize g code zs ++ [0]) := by
  have ht : ∃ t, materialize g code zs ++ [0] = 0::t := by
    cases zs with
    | nil => exact ⟨[],rfl⟩
    | cons p ps =>
      obtain ⟨t,ht⟩ := hz p.1 p.2 (by simp)
      simp [materialize,atom,ht,List.append_assoc,List.cons_append]
  obtain ⟨t,ht⟩ := ht
  exact ⟨[],t,by simp [ht,List.append_assoc]⟩

theorem cell_caps (g r : Nat) (hg : 4 ≤ g) (raw : List Nat)
    (hno : ¬ (repeated (E g) r ++ [0]) <:+: raw)
    (cs : List Pack474.C) (hcs : ∀ c ∈ cs, Pack474.good g c)
    (hf : (repeated (E g) (split cs).1 ++ materialize g Prod.fst (split cs).2 ++ [0]) <:+: raw) :
    (split cs).1 < r ∧ ∀ z j, (z,j) ∈ (split cs).2 → j < r := by
  have hz : ∀ z j, (z,j) ∈ (split cs).2 → ∃ tail, z.1 = 0::tail := fun z j h =>
    (hcs (Cell.defect z) (record_member h)).1
  refine ⟨pure_cap g r _ hg raw hno ((leading_factor g _ Prod.fst _ hz).trans hf),?_⟩
  intro z j hj
  obtain ⟨a,b,h⟩ := List.append_of_mem hj
  -- Generalize the suffix-context premise to the actual record list.
  have hc : (materialize g Prod.fst [(z,j)] ++ [0]) <:+:
      (repeated (E g) (split cs).1 ++ materialize g Prod.fst (split cs).2 ++ [0]) := by
    have hs : ∃ t, materialize g Prod.fst b ++ [0] = 0::t := by
      cases b with
      | nil => exact ⟨[],rfl⟩
      | cons p ps =>
        have hm : (p.1,p.2) ∈ (split cs).2 := by rw [h]; cases p; simp
        obtain ⟨t,ht⟩ := hz p.1 p.2 hm
        simp [materialize,atom,ht,List.append_assoc,List.cons_append]
    obtain ⟨t,ht⟩ := hs
    refine ⟨repeated (E g) (split cs).1 ++ materialize g Prod.fst a,t,?_⟩
    rw [h]
    simp [materialize,atom,List.flatMap_append,List.append_assoc] at ht ⊢
    rw [ht]
  apply pure_cap g r j hg raw hno
  apply List.IsInfix.trans _ (hc.trans hf)
  simpa [materialize,atom,List.append_assoc] using factor_middle z.1 (repeated (E g) j ++ [0]) []

#print axioms cell_caps

theorem packed5 {α : Type} (held : α) {p : List α} {raw xs : List Nat} {N d : Nat}
    (hp : p.length=16) (hn : (Join471.Trace471.rows held p raw).Nodup)
    (hraw : (Pack474.actual 5 xs ++ [0]) <:+: raw)
    (hpack : Partition467.Pack (Pack474.P 5) 5 xs N d) :
    ∃ cs : List Pack474.C, cs.length ≤ N ∧ N ≤ cs.length+1 ∧
      (cs.map Pack474.loss).sum ≤ d ∧ (∀ c ∈ cs, Pack474.good 5 c) ∧
      ((split cs).1 < 30 ∧ ∀ z j, (z,j) ∈ (split cs).2 → j < 30) := by
  obtain ⟨cs,h1,h2,h3,h4,h5⟩ := Pack474.completeSpine 5 (by decide) hpack
  have hz := Join471.Trace471.noRepeat_of_trace held p raw hn
  exact ⟨cs,h1,h2,h3,h4,cell_caps 5 30 (by decide) raw
    (Literal470.pure5 hp hz (by decide : 0≤2)) cs h4 (h5.trans hraw)⟩
#print axioms packed5

theorem packed6 {α : Type} (held : α) {p : List α} {raw xs : List Nat} {N d : Nat}
    (hp : p.length=19) (hn : (Join471.Trace471.rows held p raw).Nodup)
    (hraw : (Pack474.actual 6 xs ++ [0]) <:+: raw)
    (hpack : Partition467.Pack (Pack474.P 6) 6 xs N d) :
    ∃ cs : List Pack474.C, cs.length ≤ N ∧ N ≤ cs.length+1 ∧
      (cs.map Pack474.loss).sum ≤ d ∧ (∀ c ∈ cs, Pack474.good 6 c) ∧
      ((split cs).1 < 19 ∧ ∀ z j, (z,j) ∈ (split cs).2 → j < 19) := by
  obtain ⟨cs,h1,h2,h3,h4,h5⟩ := Pack474.completeSpine 6 (by decide) hpack
  have hz := Join471.Trace471.noRepeat_of_trace held p raw hn
  exact ⟨cs,h1,h2,h3,h4,cell_caps 6 19 (by decide) raw
    (Literal470.pure6 hp hz (by decide : 0≤2)) cs h4 (h5.trans hraw)⟩
#print axioms packed6
end Caps476
