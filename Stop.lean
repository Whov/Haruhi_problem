import Fin

/-! A start that has already reached the target and has no way to go on that reaches it again. -/
namespace N7
open SuperpermLowerBounds Hunter PreimageChain IntervalBound
set_option exponentiation.threshold 40000
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

noncomputable section
/-- the numbers of a certificate for a chain that ends right after its path `p`, with something before it -/
def stopC (M b : Nat) (p : List Nat) (PR kap G lam U u y W : Nat) : Bool :=
  and (chkS b PR U u y p) (and (Nat.beq (sumP PR 720) W) (and (Nat.ble kap 4000) (and (Nat.ble G 4000)
    (and (Nat.ble (Nat.succ U) (Nat.pow 2 720)) (and (Nat.ble (Nat.add (Nat.add G G) lam) 8191)
      (Nat.ble (Nat.add (Nat.mul kap M) 1) (Nat.add (Nat.add W (Nat.mul kap (Nat.add p.length 2))) lam)))))))
end

theorem enc_len : ∀ (p : List Nat) (y : Nat) (s : List R), Enc y p s → s.length = p.length := by
  intro p
  induction p with
  | nil => intro y s h; cases s with
    | nil => rfl
    | cons _ _ => exact h.elim
  | cons i p ih => intro y s h; cases s with
    | nil => exact h.elim
    | cons x t => simp [ih _ _ h.2.2.2]

theorem goes_end {N : Net} {f : R → Vtx 7} {w : Nat} {E : List R} (h : Goes N f w 1073741824 E) : E = [] := by
  cases E with
  | nil => rfl
  | cons y t =>
    obtain ⟨i,hi,_,_,k⟩ := h
    have : ∀ i < 30, Nat.testBit 1073741824 i = false := by decide
    rw [this i hi] at k
    cases k

theorem stop_ok {M b : Nat} {p : List Nat} {PR kap G lam U u y W : Nat} (h0 : 0 < b) (hb : b ≤ 100) 
    (h : stopC M b p PR kap G lam U u y W = true) (ring : ∀ r < 840, RingOK PR kap G U r)
    (lc : leftC b PR kap G U (G+lam) [] 1073741823 = true)
    (few1 : (u:Int) + (b-50) * (p.length+1) + 5*b*((M:Int)-1) < 720 * b)
    (few2 : ∀ k : Nat, 2 ≤ k → (k:Int) * u < 720 * b + (6*b-50) * ((k:Int) - M)) :
    ∀ l ∈ [(p,1073741824)], DeadM M b (fun k => 1 ≤ k) l := by
  intro l hl
  rw [List.mem_singleton.mp hl]
  unfold stopC at h
  obtain ⟨a1,h⟩ := and_t.mp h
  obtain ⟨a2,h⟩ := and_t.mp h
  obtain ⟨a3,h⟩ := and_t.mp h
  obtain ⟨a4,h⟩ := and_t.mp h
  obtain ⟨a5,h⟩ := and_t.mp h
  obtain ⟨a6,h⟩ := and_t.mp h
  have hk : kap ≤ 4000 := ble_t.mp a3
  have hG : G ≤ 4000 := ble_t.mp a4
  have hU : U < 2^720 := ble_t.mp a5
  have hz2 : G + G + lam ≤ 8191 := ble_t.mp a6
  have hz : G + lam ≤ 8191 := by omega
  have bal : kap * M + 1 ≤ W + kap * (p.length + 2) + lam := ble_t.mp h
  have sum : sumP PR 720 = W := beq_t.mp a2
  intro K pre s E cn hq st en
  dsimp only at en
  obtain ⟨enc,y₂,en₂,_,_⟩ := encM_enc p en
  have hE := goes_end en₂
  subst hE
  simp only [List.append_nil] at st
  obtain ⟨X,Y,hK⟩ := st.mem
  set P₀ := row0 :: s with hP
  have flat : K.flatten.Perm (P₀ ++ (X.flatten ++ (pre ++ Y.flatten))) := by
    rw [hK]
    simp only [List.flatten_append, List.flatten_cons]
    rw [show X.flatten ++ (pre ++ P₀ ++ Y.flatten) = (X.flatten ++ pre) ++ (P₀ ++ Y.flatten) by simp]
    refine (List.perm_append_comm_assoc _ _ _).trans ?_
    simp
  set Rest := X.flatten ++ (pre ++ Y.flatten) with hRest
  have lens : ∀ x ∈ P₀ ++ Rest, 1 ≤ x.len ∧ x.len ≤ 6 := fun x hx => cn.lens x (flat.mem_iff.mpr hx)
  have pw : (rowsEntries P₀ ++ rowsEntries Rest).Pairwise apart := by
    rw [← entries_cat]
    exact (entries_perm flat).pairwise cn.distinct (fun a => apart_symm a)
  have few := few_rows lens (by rw [entries_cat]; exact pw)
  rw [List.length_append] at few
  rw [List.pairwise_append] at pw
  have pos : ∀ a c, row0 :: (s ++ []) = a ++ c → a ≠ [] → 0 < total' (plain 50 b) a := fun a c e ne =>
    st.up a c (by rw [← e]; simp [hP]) ne
  obtain ⟨inv,zero⟩ := start_ok (E := []) a1 (fun x hx => lens x (by simp [hP, hx])) enc pw.1 pos
  have big := st.big
  rw [← inv.sum] at big
  have one : K.length = 1 := by
    by_contra no
    have hq : 1 ≤ K.length := hq
    have := few2 K.length (by omega)
    linarith
  have eX : X = [] ∧ Y = [] := by
    rw [hK] at one
    simp only [List.length_append, List.length_cons] at one
    exact ⟨List.length_eq_zero_iff.mp (by omega),List.length_eq_zero_iff.mp (by omega)⟩
  obtain ⟨rfl,rfl⟩ := eX
  have hRest' : Rest = pre := by simp [hRest]
  have hK' : K = [pre ++ P₀] := by rw [hK]; rfl
  have lenP : P₀.length = p.length + 1 := by rw [hP, List.length_cons, enc_len p _ s enc]
  by_cases np : pre = []
  · -- nothing before: a count of blocks
    subst np
    have fair : Fair Solo Pair (fun x : R => (x.entries.map (fun _ => (b:Int))).sum) (5*b) := by
      have e : ∀ x : R, (x.entries.map (fun _ => (b:Int))).sum = x.len * b := by
        intro x; simp [NRow.entries]
      refine ⟨by omega,?_,?_⟩
      · intro x hx
        dsimp only
        rw [e]
        have : (x.len:Int) ≤ 5 := by exact_mod_cast hx
        nlinarith
      · intro x y hx
        dsimp only
        rw [e, e]
        have : (x.len:Int) + y.len ≤ 5 := by exact_mod_cast hx.1
        nlinarith
    have t := counter_score cn (fun _ => (b:Int)) (fun _ _ _ => rfl) _ fair
    have e1 : (reps.map fun _ => (b:Int)).sum = 720 * b := by
      have g : ∀ L : List (Vtx 7), (L.map fun _ => (b:Int)).sum = L.length * b := by
        intro L; rw [List.map_const', List.sum_replicate, nsmul_eq_mul]
      rw [g reps, reps_len]; rfl
    have e2 : ∀ L : List R, total' (fun y => -(5*(b:Int)) + (y.entries.map (fun _ => (b:Int))).sum) L =
        total' (plain 50 b) L + (b-50) * L.length := by
      intro L
      induction L with
      | nil => simp [total']
      | cons x t ih =>
        simp only [total', List.map_cons, List.sum_cons, List.length_cons] at ih ⊢
        rw [ih]
        simp only [plain, NRow.entries, List.map_map, Function.comp_def, List.map_const', List.sum_replicate,
          List.length_range, nsmul_eq_mul]
        push_cast; ring
    rw [e1, hK'] at t
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.nil_append, List.length_cons, List.length_nil] at t
    rw [e2, ← inv.sum, lenP] at t
    push_cast at t few1
    nlinarith
  -- something before
  let sc := score PR kap
  have freeOf : ∀ v, (∀ a ∈ rowsEntries P₀, apart a v) → U.testBit (cl v) = false := by
    intro v hv
    by_contra no
    obtain ⟨a,ha,e⟩ := (inv.bits (cl v)).mp (by simpa using no)
    exact cl_ne (hv a ha) e
  have looseOf : ∀ M : List R, M.Sublist Rest → Loose U (fun _ => False) M := by
    intro M sub
    refine ⟨fun x hx => lens x (List.mem_append_right _ (sub.subset hx)), ?_, fun _ _ _ _ _ f => f.elim,
      pw.2.1.sublist (entries_sub sub)⟩
    intro x hx a ha
    apply freeOf
    intro b hb
    exact pw.2.2 b hb a (List.mem_flatMap.mpr ⟨x,sub.subset hx,ha⟩)
  have links : ∀ L ∈ K, List.IsChain (fun x y => edge x y = 3) L := fun L hL => chain_of_seams (cn.links L hL).2
  have gap : ∀ M : List R, M.Sublist Rest → List.IsChain (fun x y => edge x y = 3) M → total' sc M ≤ G := by
    intro M sub ch
    obtain ⟨u,v,e,le,up,_⟩ := last_minimum (M.map sc)
    obtain ⟨a,b,rfl,rfl,rfl⟩ := List.map_eq_append_iff.mp e
    refine le_trans le ?_
    apply stretch hG ring (looseOf b ((List.sublist_append_right a b).trans sub)) ch.right_of_append
    · intro y t e
      apply follows_of_chain
      rw [← e]
      exact ch.right_of_append
    · intro a' b' hab ne
      exact up (a'.map sc) (b'.map sc) (by rw [hab, List.map_append]) (by simpa using ne)
  have ch := links (pre ++ P₀) (by rw [hK']; simp)
  have x₀P : row0 ∈ P₀ := by simp [hP]
  have subPre : pre.Sublist Rest := by rw [hRest']
  have rep : ∀ O : Vtx 7 → Prop, Rep U U O := fun O v hv => Or.inl hv
  have rev : ∀ (f : R → Int) (A : List R), total' f A.reverse = total' f A := by
    intro f A; simp [total', List.sum_reverse]
  have left : total' sc pre ≤ -(lam:Int) := by
    have lo : Loose U (fun o => o ∈ row0.entries ∨ False) pre.reverse := by
      have l := looseOf pre subPre
      refine ⟨fun x hx => l.lens x (List.mem_reverse.mp hx), fun x hx => l.free x (List.mem_reverse.mp hx),
        ?_, ?_⟩
      · rintro y hy a ha o (ho|ho)
        · exact pw.2.2 o (List.mem_flatMap.mpr ⟨row0,x₀P,ho⟩) a (List.mem_flatMap.mpr ⟨y,subPre.subset (List.mem_reverse.mp hy),ha⟩)
        · exact ho.elim
      · exact (entries_perm (List.reverse_perm pre)).symm.pairwise l.pw (fun a => apart_symm a)
    have back : ∀ a c, pre.reverse = a ++ c → pre = c.reverse ++ a.reverse := by
      intro a c e
      rw [← List.reverse_append, ← e, List.reverse_reverse]
    have cp := ch.left_of_append
    have fo : Follows bwd row0 pre.reverse := by
      apply follows_back
      have : (pre ++ [row0]).reverse = row0 :: pre.reverse := by simp
      rw [← this]
      have c1 : List.IsChain (fun x y => edge x y = 3) (pre ++ [row0]) := by
        have : pre ++ P₀ = (pre ++ [row0]) ++ s := by simp [hP]
        rw [this] at ch
        exact ch.left_of_append
      exact List.isChain_reverse.mpr c1
    have on : On NB (ruleL PR kap G b) ⟨U,0,G+lam,0⟩ 1073741823 := by
      have y := lc
      unfold leftC at y
      rw [ev_eq, ev_eq, ev_eq, ev_eq, codeS_eq] at y
      have q := part_ok (p := []) (setL (PR := PR) hk hG h0 (show b ≤ 1000 by omega)).abs (fits_mk hU z20 hz (by decide)) trivial y
      refine ⟨q.1, ?_⟩
      intro i hi b' a
      have := q.2 i hi b' a
      rw [after_cat] at this
      exact this
    have gs : Goes NB bwd.first ((⟨U,0,G+lam,0⟩ : State).y) 1073741823 pre.reverse := by
      obtain ⟨x,t,e⟩ : ∃ x t, pre.reverse = x :: t := by
        cases h : pre.reverse with
        | nil => exact absurd (List.reverse_eq_nil_iff.mp h) np
        | cons x t => exact ⟨x,t,rfl⟩
      rw [e] at fo lo ⊢
      obtain ⟨j,hj,e'⟩ := bwd.sc_ok row0 x fo.1 (next_apart (by decide) lo)
      have sz := lo.lens x (by simp)
      have bits : ∀ i < 30, Nat.testBit 1073741823 i = true := by decide
      refine ⟨6*j+(x.len-1),by omega,?_,by omega,bits _ (by omega)⟩
      rw [show (6*j+(x.len-1))/6 = j by omega, ← e', ← ix0]
      rfl
    have w := walk1 (d := bwd) (r := ruleL PR kap G b) (U := U) hG pre.reverse (x := row0) (s := ⟨U,0,G+lam,0⟩) (O := fun _ => False)
      on gs (rep _) lo fo
      (by
        apply uokL pre.reverse lo.lens _ _ (by omega)
        · intro a c e
          have := st.down _ _ (back a c e)
          rw [rev] at this
          simpa using this
        · intro a c e
          have lb := (plain_bounds hb (L := a) (fun x hx => lo.lens x (by rw [e]; exact List.mem_append_left _ hx))).2
          have l : a.length ≤ Rest.length := by
            refine le_trans ?_ subPre.length_le
            rw [← List.length_reverse (as := pre), e]; simp
          have l2 : a.length ≤ 720 := by omega
          norm_num
          omega)
      (by
        intro a c e _
        right
        have e := back a c e
        have r := rev sc c
        change total' sc c ≤ G
        rw [← r]
        rw [e] at cp subPre
        exact gap _ ((List.sublist_append_left _ _).trans subPre) cp.left_of_append)
      (by
        intro a c e
        have e' := back a c e
        have cp' := cp
        have sp := subPre
        rw [e'] at cp' sp
        have g := gap a.reverse ((List.sublist_append_right _ _).trans sp) cp'.right_of_append
        rw [rev] at g
        change ((G+lam : Nat) : Int) + total' sc a ≤ 8191
        push_cast
        have : ((G + G + lam : Nat) : Int) ≤ 8191 := by exact_mod_cast hz2
        push_cast at this
        linarith)
    change ((G+lam : Nat) : Int) + total' sc pre.reverse ≤ G at w
    rw [rev] at w
    push_cast at w
    linarith
  have mid : total' sc P₀ = -(kap:Int) * P₀.length := by
    have : ∀ Q : List R, (∀ x ∈ Q, x ∈ P₀) → total' sc Q = -(kap:Int) * Q.length := by
      intro Q
      induction Q with
      | nil => intro _; simp [total']
      | cons x t ih =>
        intro hQ
        have z0 : (x.entries.map (gn PR)).sum = 0 := by
          apply List.sum_eq_zero
          intro w hw
          obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hw
          unfold gn
          rw [zero a (List.mem_flatMap.mpr ⟨x,hQ x (by simp),ha⟩)]
          rfl
        have := ih (fun y hy => hQ y (by simp [hy]))
        simp only [total', List.map_cons, List.sum_cons, List.length_cons] at this ⊢
        rw [this]
        simp only [sc, score, z0]
        push_cast; ring
    exact this P₀ (fun _ h => h)
  have bp : BlockPrice (gn PR) := by
    intro a b k
    unfold gn
    rw [cl_rot k]
  have tot := counter_score cn (gn PR) bp kap (fair_all ring)
  have sW : (reps.map (gn PR)).sum = (W:Int) := by
    rw [← sum, sumP_eq]
    exact reps_sum fun i => (pr PR i : Int)
  rw [sW, hK'] at tot
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.length_cons, List.length_nil] at tot
  have tot : (W:Int) + kap * ((0+1 : Nat) - M) ≤ total' sc (pre ++ P₀) + 0 := tot
  rw [total_append, mid, lenP] at tot
  have bal : (kap:Int) * M + 1 ≤ W + kap * (p.length + 2) + lam := by exact_mod_cast bal
  push_cast at tot
  nlinarith
/-- the sizes in a checked head -/
structure StopHead (kap G U : Nat) : Prop where
  hk : kap ≤ 4000
  hG : G ≤ 4000
  hU : U < 2^720
theorem stop_head {M b : Nat} {p : List Nat} {PR kap G lam U u y W : Nat} (h : stopC M b p PR kap G lam U u y W = true) : StopHead kap G U := by
  unfold stopC at h
  obtain ⟨_,h⟩ := and_t.mp h
  obtain ⟨_,h⟩ := and_t.mp h
  obtain ⟨a3,h⟩ := and_t.mp h
  obtain ⟨a4,h⟩ := and_t.mp h
  obtain ⟨a5,_⟩ := and_t.mp h
  exact ⟨ble_t.mp a3,ble_t.mp a4,ble_t.mp a5⟩
end N7
