import LazyWord
import LazySim

/-!
# The fast search is right
-/

namespace SuperpermLowerBounds.Tropic.Lazy

open Hunter PreimageChain SuperpermutationBounds S ChainC
open GapEval (P)
open LazyEval

section Chain

variable {p : P} (hk : p.k = 11) {L : List (List (List Nat))}
  (hchain : S.IsWChain p.k L) {ts : List (Nat × Nat)} (hmatch : MatchesWord p.k ts L)

include hk hchain hmatch

theorem extL_spec {A : Array (List Ctx)} {C : List Ctx} (hA : From A C) {Gu : Int} :
    ∀ (f : Nat) (gs : List Nat) (z i : Nat) (x : UInt64) (a : Int) (T : Array Nat), i ≤ 15 →
      x.toNat < 17592186044416 →
      x.toNat = GapEval.walk p.k (W p.k gs.reverse z i) (TropicEval.idc p.k) →
      TInv p.k (W p.k gs.reverse z i) T →
      (extL p A Gu f gs z i x a T).size ≠ 0 →
      extL p A Gu f gs z i x a T = T ∧ Rest p C ts Gu gs.reverse z i a
  | 0, gs, z, i, x, a, T, _, _, _, _, h => by simp [extL] at h
  | f + 1, gs, z, i, x, a, T, hi, hlt, hx, hT, h => by
    have hk8 : 8 ≤ p.k := by omega
    have hk15 : p.k ≤ 15 := by omega
    have hku : (keyU x).toNat = key p.k x.toNat := by rw [keyU_spec hlt, hk]
    have hkey : keyAt p.k (W p.k gs.reverse z i) (W p.k gs.reverse z i).length = key p.k x.toNat := by
      rw [keyAt_len, ← hx]
    have hfs := find_spec T (key p.k x.toNat) (probes p.k) (hashU (keyU x))
    unfold extL at h ⊢
    simp only [hku] at h ⊢
    generalize hs : find T (key p.k x.toNat) (probes p.k) (hashU (keyU x)) = s at h hfs ⊢
    by_cases hs0 : s = 0
    · subst hs0
      simp only [beq_self_eq_true, ↓reduceIte] at h ⊢
      by_cases hG : a + (p.cn : Int) * (z : Int) ≤ Gu
      · simp only [hG, ↓reduceIte] at h ⊢
        refine ⟨trivial, Rest.stop hk8 hk15 hchain hmatch (by omega) ?_ hG⟩
        obtain ⟨h', h1, h2⟩ := hfs.1 rfl
        obtain ⟨j, hj, he⟩ := hT h' h2
        exact ⟨j, hj, by rw [he, h1, hkey]⟩
      · simp [hG] at h
    · have hb : (s == 0) = false := by simpa using hs0
      have hfree := hfs.2 hs0
      simp only [hb, Bool.false_eq_true, ↓reduceIte] at h ⊢
      -- the state after this piece
      have hx1 : (if (i == 0) = true then step2 x else if (i == 8) = true then step1 x else step0 x).toNat =
          GapEval.stepPiece p.k (dOf p.k i) 4 x.toNat ∧
          (if (i == 0) = true then step2 x else if (i == 8) = true then step1 x else step0 x).toNat < 17592186044416 := by
        obtain ⟨h2, h1, h0⟩ := step_spec hlt
        rw [dOf_eq, hk]
        by_cases c1 : i = 0
        · simp only [c1, beq_self_eq_true, ↓reduceIte]; exact h2
        · by_cases c2 : i = 8
          · subst c2; exact h1
          · simp only [c1, c2, beq_iff_eq, ↓reduceIte, Nat.reduceSub]; exact h0
      obtain ⟨hx1, hlt'⟩ := hx1
      have hx' : (if (i == 0) = true then step2 x else if (i == 8) = true then step1 x else step0 x).toNat =
          GapEval.walk p.k (W p.k gs.reverse z i ++ [(dOf p.k i, 4)]) (TropicEval.idc p.k) := by
        rw [walk_succ, ← hx, hx1]
      have hT' : TInv p.k (W p.k gs.reverse z i ++ [(dOf p.k i, 4)]) (T.setIfInBounds (s - 1) (key p.k x.toNat)) := by
        rw [← hkey]; exact hT.push _ _
      clear hx1
      generalize (if (i == 0) = true then step2 x else if (i == 8) = true then step1 x else step0 x) = x' at h hx' hlt' ⊢
      have hback : (T.setIfInBounds (s - 1) (key p.k x.toNat)).setIfInBounds (s - 1) 0 = T := set_back _ _ _ hfree
      generalize T.setIfInBounds (s - 1) (key p.k x.toNat) = T' at h hT' hback ⊢
      -- putting the free place back
      have hend : ∀ {U : Array Nat} {Q : Prop}, (U.size ≠ 0 → U = T' ∧ Q) →
          (if (U.size == 0) = true then U else U.setIfInBounds (s - 1) 0).size ≠ 0 →
          (if (U.size == 0) = true then U else U.setIfInBounds (s - 1) 0) = T ∧ Q := by
        intro U Q hU hne
        by_cases hz : U.size = 0
        · simp [hz] at hne
        · obtain ⟨rfl, hQ⟩ := hU hz
          have hz' : (U.size == 0) = false := by simpa using hz
          simp only [hz', Bool.false_eq_true, ↓reduceIte]
          exact ⟨hback, hQ⟩
      have hreg : i ≠ 15 → i + 1 ≠ 8 → W p.k gs.reverse z (i + 1) = W p.k gs.reverse z i ++ [(dOf p.k i, 4)] := by
        intro _ _
        by_cases h2 : i + 1 < p.k - 3
        · exact W_step _ h2
        · exact W_irr_step _ hk8 (by omega)
      have hce : closeE 11 i = closeE p.k i := by rw [hk]
      rw [hce] at h ⊢
      by_cases hq : (closeE p.k i == 4 && i != 0) = true
      · -- nothing ends or begins here
        simp only [hq, ↓reduceIte] at h ⊢
        simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hq
        have h15 : i ≠ 15 := by
          rintro rfl
          have := closeE_last (k := p.k) (i := 15) (by omega)
          omega
        refine hend (fun hU => ?_) h
        by_cases h1 : i + 1 = 8
        · have hb2 : (i + 1 == 8) = true := by simpa using h1
          simp only [hb2, ↓reduceIte] at hU ⊢
          have hW3 := W_wrap (k := p.k) (z := z) (i := i) gs.reverse (by omega)
          obtain ⟨h4, h6⟩ := extL_spec hA f gs (z + 1) 0 x' a T' (by omega) hlt'
            (by rw [hW3]; exact hx') (by rw [hW3]; exact hT') hU
          exact ⟨h4, Rest.run hk8 (by omega) (Or.inl ⟨by omega, rfl, rfl⟩) (fun h7 => absurd hq.1 h7)
            (fun h7 => absurd h7 hq.2) h6⟩
        · have hb2 : (i + 1 == 8) = false := by simpa using h1
          simp only [hb2, Bool.false_eq_true, ↓reduceIte] at hU ⊢
          have hW3 := hreg h15 h1
          obtain ⟨h4, h6⟩ := extL_spec hA f gs z (i + 1) x' a T' (by omega) hlt'
            (by rw [hW3]; exact hx') (by rw [hW3]; exact hT') hU
          refine ⟨h4, ?_⟩
          by_cases h2 : i + 1 < p.k - 3
          · exact Rest.run hk8 (by omega) (Or.inr ⟨h2, rfl, rfl⟩) (fun h7 => absurd hq.1 h7)
              (fun h7 => absurd h7 hq.2) h6
          · exact ⟨fun _ => by omega, fun _ => by omega, fun _ => by omega, fun _ => by omega,
              fun _ h9 => h6.mid (by omega) h9⟩
      · simp only [hq, Bool.false_eq_true, ↓reduceIte] at h ⊢
        -- the part after a letter that ends here
        have hr : ∀ U : Array Nat, U = (if (closeE p.k i == 4) = true then T'
              else if covered Gu ((4 * z + closeE p.k i) :: gs) (a + gain p z (closeE p.k i)) A = true then T'
              else extL p A Gu f ((4 * z + closeE p.k i) :: gs) 0 0 x' (a + gain p z (closeE p.k i)) T') →
            U.size ≠ 0 → U = T' ∧ (closeE p.k i ≠ 4 → Nxt p C ts Gu gs.reverse z (closeE p.k i) a) := by
          intro U hU hok
          by_cases h1 : closeE p.k i = 4
          · have hb1 : (closeE p.k i == 4) = true := by simpa using h1
            rw [ite_eq_left hb1] at hU
            exact ⟨hU, fun h2 => absurd h1 h2⟩
          · have hb1 : ¬ (closeE p.k i == 4) = true := by simpa using h1
            rw [ite_eq_right hb1] at hU
            have hW2 := W_close (z := z) gs.reverse hk8 h1
            generalize closeE p.k i = e at hU hW2 h1 ⊢
            split_ifs at hU with h2
            · exact ⟨hU, fun _ => Or.inl (by simpa using covered_spec hA h2)⟩
            · rw [hU] at hok ⊢
              have hW3 : W p.k ((4 * z + e) :: gs).reverse 0 0 = W p.k gs.reverse z i ++ [(dOf p.k i, 4)] := by
                rw [W_zero _ _ hk8, List.reverse_cons, hW2]
              obtain ⟨h4, h6⟩ := extL_spec hA f ((4 * z + e) :: gs) 0 0 x' _ T' (by omega) hlt'
                (by rw [hW3]; exact hx') (by rw [hW3]; exact hT') hok
              exact ⟨h4, fun _ => Or.inr (by simpa using h6.good hk8)⟩
        generalize hrd : (if (closeE p.k i == 4) = true then _ else _ : Array Nat) = U at h ⊢
        have hr := hr U hrd.symm
        clear hrd
        by_cases hU0 : U.size = 0
        · simp [hU0] at h
        obtain ⟨hUT, hrg⟩ := hr hU0
        have hb0 : (U.size == 0) = false := by simpa using hU0
        simp only [hb0, Bool.false_eq_true, ↓reduceIte] at h ⊢
        subst hUT
        -- the irregular section that begins here
        have hv : ∀ V : Array Nat, V = (if (i == 0) = true then
              if covered Gu ((4 * z + 3) :: gs) (a + gain p z 3) A = true then U
              else extL p A Gu f gs z 8 x' a U
            else U) → V.size ≠ 0 →
            V = U ∧ (i = 0 → rawL p.k (gs.reverse ++ [4 * z + 3]) <:+: ts → Nxt p C ts Gu gs.reverse z 3 a) := by
          intro V hV hok
          by_cases h1 : i = 0
          · have hb1 : (i == 0) = true := by simpa using h1
            rw [ite_eq_left hb1] at hV
            split_ifs at hV with h2
            · exact ⟨hV, fun _ _ => Or.inl (by simpa using covered_spec hA h2)⟩
            · rw [hV] at hok ⊢
              have hW3 : W p.k gs.reverse z 8 = W p.k gs.reverse z i ++ [(dOf p.k i, 4)] := by
                rw [h1, ← W_irr _ hk8, hk]
              obtain ⟨h4, h6⟩ := extL_spec hA f gs z 8 x' a U (by omega) hlt'
                (by rw [hW3]; exact hx') (by rw [hW3]; exact hT') hok
              exact ⟨h4, fun _ h7 => h6.mid (by omega) h7⟩
          · have hb1 : ¬ (i == 0) = true := by simpa using h1
            rw [ite_eq_right hb1] at hV
            exact ⟨hV, fun h2 => absurd h2 h1⟩
        generalize hvd : (if (i == 0) = true then _ else _ : Array Nat) = V at h ⊢
        have hv := hv V hvd.symm
        clear hvd
        by_cases hV0 : V.size = 0
        · simp [hV0] at h
        obtain ⟨hVT, hqg⟩ := hv hV0
        have hb0 : (V.size == 0) = false := by simpa using hV0
        simp only [hb0, Bool.false_eq_true, ↓reduceIte] at h ⊢
        subst hVT
        refine hend (fun hU => ?_) h
        by_cases h7 : i = 15
        · have hb1 : (i == 15) = true := by simpa using h7
          simp only [hb1, ↓reduceIte] at hU ⊢
          have h8 := closeE_last (k := p.k) (i := i) (by omega)
          have h9 := hrg (by omega)
          rw [h8] at h9
          exact ⟨trivial, fun _ => by omega, fun _ => by omega, fun _ => by omega, fun _ => by omega, fun _ _ => h9⟩
        · have hb1 : (i == 15) = false := by simpa using h7
          simp only [hb1, Bool.false_eq_true, ↓reduceIte] at hU ⊢
          have h1 : i + 1 < p.k - 3 := by
            simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, not_and, not_not] at hq
            rcases closeE_cases (i := i) hk8 with h2 | ⟨_, h2⟩ | ⟨_, h2⟩
            · have := hq h2; omega
            · omega
            · omega
          have hW3 := hreg h7 (by omega)
          obtain ⟨h4, h6⟩ := extL_spec hA f gs z (i + 1) x' a V (by omega) hlt'
            (by rw [hW3]; exact hx') (by rw [hW3]; exact hT') hU
          exact ⟨h4, Rest.run hk8 (by omega) (Or.inr ⟨h1, rfl, rfl⟩) hrg hqg h6⟩

end Chain

theorem stepPiece_lt (d x : Nat) (hd : d ≤ 2) (hx : x < 17592186044416) :
    GapEval.stepPiece 11 d 4 x < 17592186044416 := by
  have hy : (UInt64.ofNat x).toNat = x := by rw [UInt64.toNat_ofNat']; omega
  obtain ⟨⟨a2, b2⟩, ⟨a1, b1⟩, ⟨a0, b0⟩⟩ := step_spec (c := UInt64.ofNat x) (by omega)
  rw [hy] at a2 a1 a0
  rw [a2] at b2
  rw [a1] at b1
  rw [a0] at b0
  have : d = 0 ∨ d = 1 ∨ d = 2 := by omega
  rcases this with rfl | rfl | rfl
  · exact b0
  · exact b1
  · exact b2

theorem walk_lt {k N : Nat} (h : ∀ d x, d ≤ 2 → x < N → GapEval.stepPiece k d 4 x < N) :
    ∀ (w : List (Nat × Nat)) (x : Nat), (∀ y ∈ w, y.1 ≤ 2 ∧ y.2 = 4) → x < N → GapEval.walk k w x < N
  | [], x, _, hx => by rw [GapEval.walk]; exact hx
  | (d, t) :: w, x, hw, hx => by
    obtain ⟨h1, h2⟩ := hw (d, t) List.mem_cons_self
    obtain rfl : t = 4 := h2
    rw [GapEval.walk]
    exact walk_lt h w _ (fun y hy => hw y (List.mem_cons_of_mem _ hy)) (h d x h1 hx)

theorem lpieces_seam (k l : Nat) : ∀ x ∈ lpieces k l, x.1 ≤ 2 ∧ x.2 = 4 := by
  intro x hx
  refine ⟨pieces_def_le k l x hx, ?_⟩
  have hs : ∀ n, ∀ y ∈ GapEval.stream k n, y.2 = 4 := by
    intro n y hy
    unfold GapEval.stream at hy
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hy
    split <;> rfl
  unfold lpieces at hx
  split_ifs at hx
  · simp only [List.mem_append, List.mem_cons, List.mem_replicate] at hx
    rcases hx with h | rfl | ⟨_, rfl⟩
    · exact hs _ _ h
    · rfl
    · rfl
  · exact hs _ _ hx

theorem laterL_spec {p : P} (hk : p.k = 11) {L : List (List (List Nat))} (hchain : S.IsWChain p.k L)
    {ts : List (Nat × Nat)} (hmatch : MatchesWord p.k ts L) {A : Array (List Ctx)} {C : List Ctx} (hA : From A C)
    {j : Job} (h : laterL p A j = true) : JobOk p C ts j := by
  obtain ⟨h1, h2⟩ := load_spec (k := p.k) j.gs
  have hlt : (load p.k j.gs).1 < 17592186044416 := by
    rw [h1]
    refine walk_lt (fun d x => by rw [hk]; exact stepPiece_lt d x) _ _ (fun y hy => ?_) ?_
    · obtain ⟨l, _, hy⟩ := List.mem_flatMap.mp hy
      exact lpieces_seam _ _ _ hy
    · rw [hk]; decide +kernel
  rw [← W_zero _ _ (by omega)] at h1 h2
  unfold laterL at h
  generalize fuel p.k = F at h
  generalize load p.k j.gs = lo at h h1 h2 hlt
  obtain ⟨x, T⟩ := lo
  simp only [bne_iff_ne] at h h1 h2 hlt
  have hx : x.toUInt64.toNat = x := by
    rw [Nat.toUInt64_eq, UInt64.toNat_ofNat']; omega
  refine ((extL_spec hk hchain hmatch hA F _ _ _ _ _ _ (by omega) (by rw [hx]; exact hlt) (by rw [hx]; exact h1) h2 ?_).2).good
    (by omega)
  exact h

/-! The copies are equal to the originals. -/

theorem copyP_zero (p : P) : copyP 0 p = p := by unfold copyP; rfl

theorem copyL_zero (l : List Nat) : copyL 0 l = l := by unfold copyL; simp

theorem copyCtx_zero (c : Ctx) : copyCtx 0 c = c := by unfold copyCtx; simp [copyL_zero]

theorem copyJob_zero (j : Job) : copyJob 0 j = j := by unfold copyJob; simp [copyL_zero]

theorem laterC_eq (p : P) (C : List Ctx) (j : Job) : laterC p C 0 j = laterL p (index C) j := by
  have h : copyCtx 0 = id := funext copyCtx_zero
  unfold laterC
  rw [copyP_zero, copyJob_zero, h, List.map_id]

/-- The bound of Theorem C from a successful run. -/
theorem covers_length_ge_of_runL {p : P} {C : List Ctx} {cut : Nat} (hk : p.k = 11)
    (hc : p.cn ≤ p.q * (p.k - 5)) (hcol : wordCollides p.k (List.replicate (p.k - 2) (0, 4)) = true)
    (hcond : ConditionsC p.k p.cn p.bn p.q) (h : runL p C cut = true) :
    ∀ w : List (Fin p.k), Covers w → boundC p.k p.cn p.bn p.q ≤ w.length := by
  unfold runL searchL at h
  simp only [Bool.and_eq_true, List.all_map, List.all_eq_true] at h
  refine covers_length_ge (by omega) (by omega) hc hcol hcond h.1.1 h.1.2 fun L hchain ts hmatch c hc => ?_
  refine first_spec (by omega) (by omega) hchain hmatch (index_from C) (h.2.1 c hc) fun j hj =>
    laterL_spec hk hchain hmatch (index_from C) (laterC_eq p C j ▸ allPar_spec h.2.2 j ?_)
  exact List.mem_flatMap.mpr ⟨_, List.mem_map_of_mem hc, hj⟩

end SuperpermLowerBounds.Tropic.Lazy

#print axioms SuperpermLowerBounds.Tropic.Lazy.covers_length_ge_of_runL
