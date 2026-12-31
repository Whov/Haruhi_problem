import CoverToChains
import PricedCut

/-!
A covering word of length at most 46135 gives disjoint weight-three chains that satisfy the priced
inequality for every fair block price at the same time.
-/
namespace PricedBridge

open SuperpermLowerBounds Hunter PreimageChain IntervalBound CoverToChains

/-- One row with a hole. -/
def Solo (a : R) : Prop := a.len ≤ 6
/-- Two rows inside one seven-cycle with a common hole just before the first. -/
def Pair (a b : R) : Prop := a.len + b.len ≤ 6 ∧ b.entry = tau2V^[6 - b.len] a.entry

variable {c : NConfig 8}

theorem ends (hv : c.Valid) (h : H) (hh : h ∈ c.hanging)
    (cost : extra h = 0) : PEnd Solo Pair h.rows := by
  have fe := free_ends hv h hh cost
  have h₀ := hv.w0_ge h hh
  have h₁ := hv.w1_ge h hh
  unfold extra at cost
  refine ⟨fe.1,?_⟩
  intro a b middle s
  have u := fe.2 a b middle s
  have eb : h.rows.getLast? = some b := List.getLast?_eq_some_iff.mpr ⟨a :: middle,s⟩
  have ea : h.rows.head? = some a := by rw [s];rfl
  have hb : b ∈ h.rows := by simp [s]
  have ha : a ∈ h.rows := by simp [s]
  have l := hv.hanging_len h hh b hb
  have la := hv.hanging_len h hh a ha
  have rel := (hv.free_attachment (by decide) hh eb ea (by omega) (by omega)).2.1
  rw [after_last b l] at rel
  refine ⟨u,?_⟩
  rw [rel, ← Function.iterate_succ_apply' tau2V, ← Function.iterate_add_apply]
  have e : 6 - b.len + (b.len + 1) = 7 := by omega
  rw [e]
  exact (tau2V_period (k:=8) (by decide) _).symm

/-- Everything the search needs: disjoint chains, and the priced cut. -/
theorem priced_family (hv : c.Valid) (hc : c.cost ≤ 770) :
    ∃ F, PCut edge Solo Pair (source c) 771 F ∧
      (rowsEntries F.flatten).Pairwise apart ∧ (∀ x ∈ F.flatten, 1 ≤ x.len ∧ x.len ≤ 7) := by
  have hcost : c.kernel.length + excess edge c.kernel +
      (c.hanging.map fun a => a.rows.length + excess edge a.rows + extra a).sum + 1 ≤ 771 := by
    have := hc
    simp only [costs]
    exact Nat.succ_le_succ hc
  obtain ⟨F,cut⟩ := pextract edge Solo Pair NHanging.rows extra c.kernel c.hanging 771
    (by rw [weights]; exact hv.kernel_seams)
    (fun a ha => by rw [weights];exact hv.hanging_seams a ha)
    (ends hv) hcost
  refine ⟨F,cut,?_,fun x hx => source_len hv x (cut.sub.subset hx)⟩
  apply preserve_pairwise NRow.entries cut.sub
  change ((source c).flatMap NRow.entries).Pairwise apart
  rw [src_entries]
  exact hv.distinct

/-- Conditional bound: if no family can satisfy all of this, every covering word has at least 46136 letters. -/
def Family (F : List (List R)) (T : (R → Int) → Int) : Prop :=
  (rowsEntries F.flatten).Pairwise apart ∧ (∀ x ∈ F.flatten, 1 ≤ x.len ∧ x.len ≤ 7) ∧ Simple edge F ∧
  useCount F ≤ 771 ∧
  ∀ v k, Fair Solo Pair v k → T v + k * (useCount F : Int) ≤ total v F.flatten + k * 771

/-- A block price: the same for every rotation of a block. -/
def BlockPrice (p : Vtx 8 → Int) : Prop := ∀ x y : Vtx 8, (x : List ℕ) ~r (y : List ℕ) → p x = p y

/-- Value of a row at hole price `b`, scale `a`: `b * blocks + prices`. -/
noncomputable def worth (b : Int) (p : Vtx 8 → Int) (x : R) : Int := b * x.len + (x.entries.map p).sum

theorem worth_total (b : Int) (p : Vtx 8 → Int) (L : List R) :
    total (worth b p) L = b * (rowsEntries L).length + ((rowsEntries L).map p).sum := by
  induction L with
  | nil => simp [total, rowsEntries]
  | cons x t ih =>
    have h : x.entries.length = x.len := by simp [NRow.entries]
    have e : rowsEntries (x :: t) = x.entries ++ rowsEntries t := by simp [rowsEntries]
    simp only [total] at ih ⊢
    rw [List.map_cons, List.sum_cons, ih, e, List.length_append, List.map_append, List.sum_append, h]
    unfold worth
    push_cast
    ring

/-- Two lists that hold the same blocks, each once, give the same sum. -/
theorem sums_eq (p : Vtx 8 → Int) (hp : BlockPrice p) : ∀ (A B : List (Vtx 8)), A.Pairwise apart → B.Pairwise apart →
      (∀ a ∈ A, ∃ b ∈ B, (a : List ℕ) ~r (b : List ℕ)) → (∀ b ∈ B, ∃ a ∈ A, (b : List ℕ) ~r (a : List ℕ)) →
      (A.map p).sum = (B.map p).sum := by
    intro A
    induction A with
    | nil =>
      intro B _ _ _ g
      cases B with
      | nil => rfl
      | cons b t => obtain ⟨a,ha,_⟩ := g b (by simp); simp at ha
    | cons a t ih =>
      intro B da db f g
      obtain ⟨b,hb,r⟩ := f a (by simp)
      obtain ⟨l,s,rfl⟩ := List.append_of_mem hb
      rw [List.pairwise_cons] at da
      rw [List.pairwise_append] at db
      obtain ⟨dl,ds,dc⟩ := db
      rw [List.pairwise_cons] at ds
      have notb : ∀ x ∈ l ++ s, ¬ ((x : List ℕ) ~r (b : List ℕ)) := by
        intro x hx k
        rcases List.mem_append.mp hx with m|m
        · exact dc x m b (by simp) k
        · exact ds.1 x m k.symm
      have rec' := ih (l ++ s) da.2 (List.pairwise_append.mpr ⟨dl,ds.2,fun x hx y hy => dc x hx y (by simp [hy])⟩)
        (by
          intro x hx
          obtain ⟨y,hy,k⟩ := f x (by simp [hx])
          rcases List.mem_append.mp hy with m|m
          · exact ⟨y,by simp [m],k⟩
          · rcases List.mem_cons.mp m with rfl|m
            · exact (da.1 x hx (r.trans k.symm)).elim
            · exact ⟨y,by simp [m],k⟩)
        (by
          intro y hy
          obtain ⟨x,hx,k⟩ := g y (by
            rcases List.mem_append.mp hy with m|m <;> simp [m])
          rcases List.mem_cons.mp hx with rfl|m
          · exact (notb y hy (k.trans r)).elim
          · exact ⟨x,m,k⟩)
      rw [List.map_cons, List.sum_cons, rec', hp a b r]
      simp only [List.map_append, List.sum_append, List.map_cons, List.sum_cons]
      ring

/-- Sum of a block price over any list that holds every block exactly once is the same. -/
theorem all_blocks (hv : c.Valid) (p : Vtx 8 → Int) (hp : BlockPrice p) (reps : List (Vtx 8))
    (d : reps.Pairwise apart) (cov : ∀ v : Vtx 8, ∃ e ∈ reps, (v : List ℕ) ~r (e : List ℕ)) :
    ((rowsEntries (source c)).map p).sum = (reps.map p).sum := by
  apply sums_eq p hp
  · have := hv.distinct
    rw [← src_entries] at this
    exact this
  · exact d
  · intro a _; exact cov a
  · intro b _
    obtain ⟨e,he,k⟩ := hv.cover b
    rw [← src_entries] at he
    exact ⟨e,he,k⟩

/-- A family of chains as the search sees it. `W p` is the sum of the price over all 5040 blocks. -/
structure Counter (F : List (List R)) (reps : List (Vtx 8)) : Prop where
  distinct : (rowsEntries F.flatten).Pairwise apart
  lens : ∀ x ∈ F.flatten, 1 ≤ x.len ∧ x.len ≤ 7
  links : Simple edge F
  uses : useCount F ≤ 771
  /-- at hole price `b` (scale `a`) and block price `p` -/
  value : ∀ (a b : Int) (p : Vtx 8 → Int), BlockPrice p → Fair Solo Pair (worth b p) (7 * b - a) →
    b * 5040 + (reps.map p).sum + (7 * b - a) * (useCount F : Int) ≤
      total (worth b p) F.flatten + (7 * b - a) * 771

theorem lower_conditional (reps : List (Vtx 8)) (d : reps.Pairwise apart) (len : reps.length = 5040)
    (cov : ∀ v : Vtx 8, ∃ e ∈ reps, (v : List ℕ) ~r (e : List ℕ))
    (exclusion : ∀ F, ¬ Counter F reps)
    (word : List (Fin 8)) (covers : SuperpermutationBounds.Covers word) :
    46136 ≤ word.length := by
  have h : hpv 8 + 50 + 1 ≤ word.length := by
    apply covers_length_gt_of_no_stdConfig (by decide) 50 _ word covers
    intro c hv bound
    obtain ⟨F,cut,dis,lens⟩ := priced_family hv bound
    refine exclusion F ⟨dis,lens,cut.links,cut.le,?_⟩
    intro a b p hp fair
    have z := cut.value _ _ fair
    rw [worth_total, all_blocks hv p hp reps d cov] at z
    have one := all_blocks hv (fun _ => 1) (fun _ _ _ => rfl) reps d cov
    simp only [List.map_const', List.sum_replicate, nsmul_eq_mul, mul_one, len] at one
    rw [one] at z
    simpa using z
  exact h

end PricedBridge
