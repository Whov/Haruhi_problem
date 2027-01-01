import K8.Fin

/-! Starts that die out by themselves: no prices needed. -/
namespace K8
open SuperpermLowerBounds Hunter PreimageChain IntervalBound
set_option exponentiation.threshold 90000
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

theorem fair0 : FairOK 0 0 := by
  intro a _ j _
  have z : ∀ i, pb 0 i = 0 := by intro i; simp [pb, pr]
  unfold rP
  simp [z]

set_option maxRecDepth 100000 in
theorem right_good {b T PR kap G U u y z : Nat} (fair : FairOK PR kap) (hk : kap ≤ 4095) (hG : G ≤ 4095) (hU : U < 2^6732) (hu : u < 2^20) (hy : y < 40320)
    (h0 : 0 < b) (hb : b ≤ 1000) (yes : rightC b T PR kap G U u z y = true) : GoodW NF (ruleR PR kap G b T) ⟨U,u,z,y⟩ := by
  have ab : Abs NF (ruleR PR kap G b T) (pR trF tsF PR kap G b T) (xR trF tsF PR kap b) := (setR (PR := PR) (g := T) (kap := kap) (G := G) (by omega) (by omega) h0 hb (small_of fair (by omega))).abs
  have hs : ∀ y < 40320, ∀ k < 5, ∀ e < 7, ps (ruleR PR kap G b T).PR (NF.bl (NF.sc y k)) e ≤ (ruleR PR kap G b T).kap + 4095 := by
    intro y hy k hk5 e he
    refine le_trans (ps_mono _ _ (show e ≤ 6 by omega)) ?_
    have lt := tabF.sc_lt y hy k hk5
    change ps PR (NF.bl (sct tsF y k)) 6 ≤ kap + 4095
    rw [ps_row]
    exact rP_le fair (by omega)
  have yes : ∀ Z, Z = 4096 → nextW (pR trF tsF PR kap G b T) (xR trF tsF PR kap b) 1000 (wide (pR trF tsF PR kap G b T) (xR trF tsF PR kap b) 1000 1000)
      (Nat.sub z Z) (⟨U,u,Nat.sub z (Nat.sub z Z),y⟩ : State).code = true := by
    rintro _ rfl
    unfold rightC at yes
    rw [ev_eq, ev_eq, codeS_eq] at yes
    exact yes
  have key : ∀ Z, Z = 4096 → GoodW NF (ruleR PR kap G b T) ⟨U,u,z,y⟩ := by
    intro Z hZ
    have yes := yes Z hZ
    have g := nextW_ok ab hG (s := ⟨U,u,z-(z-Z),y⟩) (fun s h => wide_ok ab hG hk hs 1000 s h) (z-Z) ⟨hU,hu,by dsimp only; omega,hy⟩ yes
    have e : z - (z-Z) + (z-Z) = z := by omega
    dsimp only at g
    rw [e] at g
    exact g
  exact key _ rfl


noncomputable section
/-- no walk that goes on reaches the target -/
def deadC (b T : Nat) (p : List Nat) (U u y : Nat) : Bool :=
  and (chkS b 0 U u y p) (and (Nat.ble (Nat.succ U) (Nat.pow 2 6732)) (and (Nat.ble (Nat.succ u) (Nat.pow 2 20)) (and (Nat.ble (Nat.succ y) 40320)
    (rightC b T 0 0 0 U u 1 y))))
end

theorem deadC_ok {M b T : Nat} {p : List Nat} {U u y : Nat} (h0 : 0 < b) (hb : b ≤ 1000) (h : deadC b T p U u y = true) (Q : Nat → Prop)
    (hT : ∀ k, Q k → ∀ t : Int, 5040 * b + (7*b-200) * ((k:Int) - M) ≤ k * t → (T:Int) ≤ t) : Dead M b Q p := by
  unfold deadC at h
  obtain ⟨h1,h⟩ := and_t.mp h
  obtain ⟨h2,h⟩ := and_t.mp h
  obtain ⟨h3,h⟩ := and_t.mp h
  obtain ⟨h4,h⟩ := and_t.mp h
  have good := right_good (z := 1) fair0 (by decide) (by decide) (ble_t.mp h2) (ble_t.mp h3) (ble_t.mp h4) h0 hb h
  intro K pre s E cn hq st enc
  obtain ⟨X,Y,hK⟩ := st.mem
  have mem : pre ++ (row0 :: (s ++ E)) ∈ K := by rw [hK]; simp
  have sub : List.Sublist (row0 :: (s ++ E)) K.flatten :=
    (List.sublist_append_right _ _).trans (List.sublist_flatten_of_mem mem)
  have lens : ∀ x ∈ row0 :: (s ++ E), 1 ≤ x.len ∧ x.len ≤ 7 := fun x hx => cn.lens x (sub.subset hx)
  have pw : (rowsEntries ((row0 :: s) ++ E)).Pairwise apart := cn.distinct.sublist (entries_sub sub)
  have few := few_rows lens pw
  rw [entries_cat, List.pairwise_append] at pw
  have pos : ∀ a c, row0 :: (s ++ E) = a ++ c → a ≠ [] → 0 < total' (plain 200 b) a := fun a c e ne => st.up a c e ne
  obtain ⟨inv,_⟩ := start_ok (E := E) h1 (fun x hx => lens x (by simp [hx])) enc pw.1 pos
  obtain ⟨m,w,hm,lw,hy⟩ := inv.last
  have wP : w ∈ row0 :: s := by rw [hm]; simp
  have ch : List.IsChain (fun x y => edge x y = 3) (row0 :: (s ++ E)) := (chain_of_seams (cn.links _ mem).2).right_of_append
  have pE : ∀ a, (u:Int) + total' (plain 200 b) a = total' (plain 200 b) ((row0 :: s) ++ a) := by
    intro a
    rw [total_append, ← inv.sum]
  have zero : ∀ A : List R, total' (score 0 0) A = 0 := by
    intro A
    have : ∀ x, score 0 0 x = 0 := by
      intro x
      unfold score
      have : ∀ v ∈ x.entries.map (gn 0), v = 0 := by
        intro v hv
        obtain ⟨a,_,rfl⟩ := List.mem_map.mp hv
        simp [gn, pb, pr]
      rw [List.sum_eq_zero this]; rfl
    unfold total'
    apply List.sum_eq_zero
    intro v hv
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp hv
    exact this x
  have w := walkW (d := fwd) (r := ruleR 0 0 0 b T) (U := U) (Nat.zero_le _) (hsF fair0) E (x := w) (s := ⟨U,u,1,y⟩) (O := fun _ => False) lw good hy
    (fun v hv => Or.inl hv)
    (by
      refine ⟨fun x hx => lens x (by simp [hx]), ?_, ?_, pw.2.1⟩
      · intro x hx a ha
        by_contra no
        obtain ⟨c,hc,e⟩ := (inv.bits (cl a)).mp (by simpa using no)
        exact cl_ne (pw.2.2 c hc a (List.mem_flatMap.mpr ⟨x,hx,ha⟩)) e
      · rintro x hx a ha o (ho|ho)
        · exact pw.2.2 o (List.mem_flatMap.mpr ⟨w,wP,ho⟩) a (List.mem_flatMap.mpr ⟨x,hx,ha⟩)
        · exact ho.elim)
    (by
      apply follows_of_chain
      have : row0 :: (s ++ E) = m ++ (w :: E) := by
        change (row0 :: s) ++ E = _
        rw [hm]; simp
      rw [this] at ch
      exact ch.right_of_append)
    (by
      apply uokR E (fun x hx => lens x (by simp [hx]))
      · intro a c e ne
        rw [pE a]
        exact pos _ c (by rw [e]; simp) (by simp)
      · intro a c e
        rw [pE a]
        have := (plain_bounds hb (L := (row0 :: s) ++ a) (by
          intro x hx
          apply lens
          rw [e]
          have : (row0 :: s) ++ a ⊆ row0 :: (s ++ (a ++ c)) := by
            rw [show row0 :: (s ++ (a ++ c)) = ((row0 :: s) ++ a) ++ c by simp]
            exact List.subset_append_left _ _
          exact this hx))
        have l : ((row0 :: s) ++ a).length ≤ (row0 :: (s ++ E)).length := by rw [e]; simp
        norm_num at this ⊢
        simp only [List.length_append, List.length_cons] at l few this
        omega
      · rw [pE E]; exact hT _ hq _ st.big)
    (by
      intro a c _ _
      right
      change total' (score 0 0) c ≤ _
      rw [zero]
      exact Int.natCast_nonneg _)
    (by
      intro a c e _
      change total' (score 0 0) c ≤ _
      rw [zero]
      exact Int.natCast_nonneg _)
  change ((1:Nat):Int) + total' (score 0 0) E ≤ _ at w
  rw [zero] at w
  norm_num at w
  exact Nat.not_succ_le_zero 0 w

end K8
