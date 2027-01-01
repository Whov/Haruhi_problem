import K8.Sound

/-! From the evaluations to the bound. -/
namespace K8
open SuperpermLowerBounds Hunter PreimageChain IntervalBound
set_option exponentiation.threshold 90000
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

noncomputable section
/-- the search to the left -/
def leftC (b PR kap G U z : Nat) : Bool := slow NB (ruleL PR kap G b) 200 U 0 z 0
/-- the search to the right -/
def rightC (b g PR kap G U u z y : Nat) : Bool :=
  ev (Nat.sub z 4096) fun h => ev (Nat.add (Nat.mul U (Nat.pow 2 116)) (Nat.add (Nat.mul (Nat.sub 8191 (Nat.sub z h)) (Nat.pow 2 102)) (Nat.add (Nat.mul u (Nat.pow 2 32)) (Nat.succ y)))) fun S =>
    nextW (pR trF tsF PR kap G b g) (xR trF tsF PR kap b) 1000 (wide (pR trF tsF PR kap G b g) (xR trF tsF PR kap b) 1000 1000) h S
/-- the numbers of a certificate; `I`: the places of the price table without a block -/
def headC (I M b q : Nat) (more : Bool) (p : List Nat) (PR kap G L U u y W z : Nat) : Bool :=
  and (chkS b PR U u y p) (and (Nat.beq (sumP PR 6732) W) (and (Nat.beq (Nat.land PR I) 0) (and (fairC PR kap) (and (Nat.ble kap 4095) (and (Nat.ble G 4095) (and (Nat.ble L G)
    (and (Nat.ble (Nat.succ U) (Nat.pow 2 6732)) (and (Nat.ble 1 q) (and (or more.not (Nat.ble G kap))
      (and (Nat.ble (Nat.succ u) (Nat.pow 2 20)) (and (Nat.ble (Nat.succ y) 40320)
      (and (Nat.ble (Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul kap M) L) (Nat.mul (Nat.sub q 1) G)) G) 1)
        (Nat.add (Nat.add W (Nat.mul kap (Nat.add q (Nat.add p.length 1)))) z)) (leftC b PR kap G U (Nat.sub G L))))))))))))))

/-- do the parts cover the whole search? -/
def partsC (B : Nat) (ps : List (List Nat × Nat)) : Bool :=
  and (ps.any fun a => a.1.isEmpty) (ps.all fun a => and (Nat.ble a.1.length B) (and (Nat.testBit a.2 35)
    (all (fun i => or (Nat.testBit a.2 i) (ps.any fun c => decide (c.1 = a.1 ++ [i]))) 35)))
def covS (b T n : Nat) (L : List (List Nat)) : Bool :=
  ev (mk (NF.bl 0) 6) fun U => ev (NF.ls 0 6) fun y => cov b T n L U 200 y
end

theorem fa_nil {α : Type} {P : α → Prop} : ∀ x ∈ ([] : List α), P x := by simp
theorem fa_cons {α : Type} {P : α → Prop} {a : α} {l : List α} (h : P a) (t : ∀ x ∈ l, P x) : ∀ x ∈ a :: l, P x := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl|hx
  · exact h
  · exact t x hx
theorem fa_cat {α : Type} {P : α → Prop} {a l : List α} (h : ∀ x ∈ a, P x) (t : ∀ x ∈ l, P x) : ∀ x ∈ a ++ l, P x := by
  intro x hx
  rcases List.mem_append.mp hx with hx|hx
  · exact h x hx
  · exact t x hx

theorem parts_ok {N : Net} {r : Rule} {P : Nat → Nat → Nat} {X : Nat → Nat} (su : Abs N r P X) {n B : Nat}
    {ps : List (List Nat × Nat)} {s : State} (h : s.Fits) (c : partsC B ps = true)
    (yes : ∀ a ∈ ps, nodeP P X a.1 a.2 n s.code = true) : Good N r s := by
  obtain ⟨c0,c1⟩ := and_t.mp c
  have key : ∀ d p, B + 1 ≤ p.length + d → (∃ m, (p,m) ∈ ps) → Along N r s p → Good N r (after N r s p) := by
    intro d
    induction d with
    | zero =>
      intro p hp ⟨m,hm⟩ _
      have := ble_t.mp (and_t.mp (List.all_eq_true.mp c1 _ hm)).1
      dsimp only at this
      omega
    | succ d ih =>
      intro p hp ⟨m,hm⟩ al
      have q := and_t.mp (and_t.mp (List.all_eq_true.mp c1 _ hm)).2
      dsimp only at q
      obtain ⟨top,q⟩ := q
      let kids := (List.range 35).filter fun i => ps.any fun c => decide (c.1 = p ++ [i])
      refine good_split su h (yes _ hm) kids ?_ top ?_ al
      · refine all_intro fun i hi => ?_
        by_cases e : i = 35
        · subst e; exact or_t.mpr (Or.inl top)
        rcases or_t.mp (all_ok q i (by omega)) with a|a
        · exact or_t.mpr (Or.inl a)
        · refine or_t.mpr (Or.inr (List.any_eq_true.mpr ⟨i,?_,beq_t.mpr rfl⟩))
          exact List.mem_filter.mpr ⟨List.mem_range.mpr (by omega),a⟩
      · intro i hi al'
        have := (List.mem_filter.mp hi).2
        obtain ⟨c,hc,e⟩ := List.any_eq_true.mp this
        have e := of_decide_eq_true e
        exact ih _ (by rw [List.length_append, List.length_singleton]; omega) ⟨c.2,by rw [← e]; exact hc⟩ al'
  obtain ⟨a,ha,e⟩ := List.any_eq_true.mp c0
  have e := List.isEmpty_iff.mp e
  exact key (B+1) [] (by simp) ⟨a.2,by rw [← e]; exact ha⟩ trivial

theorem one_part : partsC 0 [([],68719476735)] = true := by decide +kernel

/-- a place of a row done in parts -/
theorem place_ok {PR kap G U a j B : Nat} (fa : FairOK PR kap) (hk : kap ≤ 4096) (hG : G ≤ 4096) (hU : U < 2^6732) (ha : a < 5760) (hj : j < 7)
    {ps : List (List Nat × Nat)} (c : partsC B ps = true) (yes : ∀ x ∈ ps, gapP PR kap G U a j x.1 x.2 = true)
    (big : kap < rP PR a) (dis : U &&& rm a = 0) : Good NF (ruleN PR kap G) (rS' U kap (rP PR a) a j) :=
  parts_ok (n := 1000) (setN (PR := PR) (by omega) (by omega) (small_of fa (by omega))).abs (rS_fits fa ha hj hU dis) c fun x hx => gapP_eq fa ha (yes x hx) big

structure Head (M b q : Nat) (more : Bool) (p : List Nat) (PR kap G L U u y W z : Nat) : Prop where
  path : chkS b PR U u y p = true
  sum : sumP PR 6732 = W
  none : ∀ i < 6732, isB i = false → pb PR i = 0
  fair : FairOK PR kap
  hk : kap ≤ 4095
  hG : G ≤ 4095
  hL : L ≤ G
  hU : U < 2^6732
  q1 : 1 ≤ q
  bal : kap * M + L + (q-1) * G + G + 1 ≤ W + kap * (q + (p.length+1)) + z
  up : more = true → G ≤ kap
  hu : u < 2^20
  hy : y < 40320
  left : Good NB (ruleL PR kap G b) ⟨U,0,G-L,0⟩

theorem head_ok {I M b q : Nat} {more : Bool} {p : List Nat} {PR kap G L U u y W z : Nat} (hI : INV0 6732 = I)
    (h : headC I M b q more p PR kap G L U u y W z = true) : Head M b q more p PR kap G L U u y W z := by
  unfold headC at h
  obtain ⟨a1,h⟩ := and_t.mp h
  obtain ⟨a2,h⟩ := and_t.mp h
  obtain ⟨i1,h⟩ := and_t.mp h
  obtain ⟨i2,h⟩ := and_t.mp h
  obtain ⟨a3,h⟩ := and_t.mp h
  obtain ⟨a4,h⟩ := and_t.mp h
  obtain ⟨a5,h⟩ := and_t.mp h
  obtain ⟨a6,h⟩ := and_t.mp h
  obtain ⟨a7,h⟩ := and_t.mp h
  obtain ⟨a9,h⟩ := and_t.mp h
  obtain ⟨b1,h⟩ := and_t.mp h
  obtain ⟨b2,h⟩ := and_t.mp h
  obtain ⟨h,l⟩ := and_t.mp h
  refine ⟨a1,beq_t.mp a2,no_price (by rw [hI]; exact beq_t.mp i1),fairC_ok i2,ble_t.mp a3,ble_t.mp a4,ble_t.mp a5,ble_t.mp a6,ble_t.mp a7,ble_t.mp h,?_,
    ble_t.mp b1,ble_t.mp b2,slow_good _ _ l⟩
  intro m
  subst m
  exact ble_t.mp a9

theorem closed_of {M b T q : Nat} {more : Bool} {p : List Nat} {PR kap G L U u y W z : Nat} (h : Head M b q more p PR kap G L U u y W z)
    (gap : ∀ r < 5760, RingOK PR kap G U r)
    (right : z = 0 ∨ GoodW NF (ruleR PR kap G b T) ⟨U,u,z,y⟩) : Closed M b T q more p PR kap G L U u y W z :=
  { path := h.path, sum := h.sum, none := h.none, fair := h.fair, hk := le_trans h.hk (by decide), hG := le_trans h.hG (by decide), hL := h.hL, hU := h.hU, q1 := h.q1, bal := h.bal,
    up := h.up, gap := gap, left := h.left, right := right }

theorem codeS_eq (U u z y : Nat) : Nat.add (Nat.mul U (Nat.pow 2 116)) (Nat.add (Nat.mul (Nat.sub 8191 z) (Nat.pow 2 102)) (Nat.add (Nat.mul u (Nat.pow 2 32)) (Nat.succ y))) =
    (⟨U,u,z,y⟩ : State).code := by
  change U * 2^116 + ((8191 - z) * 2^102 + (u * 2^32 + (y + 1))) = _
  unfold State.code
  norm_num
  omega

set_option maxRecDepth 100000 in
theorem Head.right {M b T q : Nat} {more : Bool} {p : List Nat} {PR kap G L U u y W z : Nat} (h : Head M b q more p PR kap G L U u y W z)
    (h0 : 0 < b) (hb : b ≤ 1000) (yes : rightC b T PR kap G U u z y = true) : z = 0 ∨ GoodW NF (ruleR PR kap G b T) ⟨U,u,z,y⟩ := by
  right
  have hk := h.hk
  have hG := h.hG
  have ab : Abs NF (ruleR PR kap G b T) (pR trF tsF PR kap G b T) (xR trF tsF PR kap b) := (setR (PR := PR) (g := T) (kap := kap) (G := G) (by omega) (by omega) h0 hb (small_of h.fair (by omega))).abs
  have hs : ∀ y < 40320, ∀ k < 5, ∀ e < 7, ps (ruleR PR kap G b T).PR (NF.bl (NF.sc y k)) e ≤ (ruleR PR kap G b T).kap + 4095 := by
    intro y hy k hk e he
    refine le_trans (ps_mono _ _ (show e ≤ 6 by omega)) ?_
    have lt := tabF.sc_lt y hy k hk
    change ps PR (NF.bl (sct tsF y k)) 6 ≤ kap + 4095
    rw [ps_row]
    exact rP_le h.fair (by omega)
  have yes : ∀ Z, Z = 4096 → nextW (pR trF tsF PR kap G b T) (xR trF tsF PR kap b) 1000 (wide (pR trF tsF PR kap G b T) (xR trF tsF PR kap b) 1000 1000)
      (Nat.sub z Z) (⟨U,u,Nat.sub z (Nat.sub z Z),y⟩ : State).code = true := by
    rintro _ rfl
    unfold rightC at yes
    rw [ev_eq, ev_eq, codeS_eq] at yes
    exact yes
  have key : ∀ Z, Z = 4096 → GoodW NF (ruleR PR kap G b T) ⟨U,u,z,y⟩ := by
    intro Z hZ
    have yes := yes Z hZ
    have g := nextW_ok ab hG (s := ⟨U,u,z-(z-Z),y⟩) (fun s h => wide_ok ab hG hk hs 1000 s h) (z-Z) ⟨h.hU,h.hu,by dsimp only; omega,h.hy⟩ yes
    have e : z - (z-Z) + (z-Z) = z := by omega
    dsimp only at g
    rw [e] at g
    exact g
  exact key _ rfl

theorem rings_cat {X : Nat → Prop} {a b c : Nat} (h : ∀ r, a ≤ r → r < b → X r) (k : ∀ r, b ≤ r → r < c → X r) :
    ∀ r, a ≤ r → r < c → X r := by
  intro r h1 h2
  by_cases q : r < b
  · exact h r h1 q
  · exact k r (by omega) h2
theorem rings_all {X : Nat → Prop} (h : ∀ r, 0 ≤ r → r < 5760 → X r) : ∀ r < 5760, X r := fun r hr => h r (Nat.zero_le _) hr
theorem one_ring {X : Nat → Prop} {a : Nat} (h : X a) : ∀ r, a ≤ r → r < a+1 → X r := by
  intro r h1 h2
  have : r = a := by omega
  subst this; exact h
theorem places {ms : Nat} {js : List Nat} {X : Nat → Prop} {A B : Prop} (c : all (fun j => or (Nat.testBit ms j) (js.any (Nat.beq j))) 7 = true)
    (h : ∀ j ∈ js, A → B → X j) : ∀ j < 7, Nat.testBit ms j = false → A → B → X j := by
  intro j hj no
  rcases or_t.mp (all_ok c j hj) with q|q
  · rw [no] at q; contradiction
  · obtain ⟨i,hi,e⟩ := List.any_eq_true.mp q
    have e := beq_t.mp e
    subst e; exact h _ hi

theorem Head.rows {M b q : Nat} {more : Bool} {p : List Nat} {PR kap G L U u y W z lo n : Nat} (h : Head M b q more p PR kap G L U u y W z)
    (hn : lo + n ≤ 5760) (yes : gapC PR kap G U lo n = true) : ∀ r, lo ≤ r → r < lo + n → RingOK PR kap G U r :=
  gapC_ok h.fair (by have := h.hk; omega) (by have := h.hG; omega) h.hU hn yes

theorem no_chains {M b T n : Nat} {L : List (List Nat)} {Q : Nat → Prop} (hb : 200 < b) (c : covS b T n L = true)
    (pos : ∀ k, Q k → 0 < 5040 * (b:Int) + (7*b-200) * ((k:Int) - M))
    (hT : ∀ k, Q k → ∀ t : Int, 5040 * (b:Int) + (7*b-200) * ((k:Int) - M) ≤ k * t → (T:Int) ≤ t)
    (dead : ∀ l ∈ L, Dead M b Q l) (F : List (List R)) (h : Counter M F reps) : ¬ Q F.length := by
  intro hq
  obtain ⟨K,pre,P,hK,len,st⟩ := start_exists reps_apart reps_cover reps_len h (A := 200) (B := b) (by decide) (by omega) (pos _ hq)
  obtain ⟨E,rfl⟩ := st.head
  obtain ⟨X,Y,e⟩ := st.mem
  have mem : pre ++ (row0 :: E) ∈ K := by rw [e]; simp [row0]
  have ch : List.IsChain (fun x y => edge x y = 3) (row0 :: E) := (chain_of_seams (hK.links _ mem).2).right_of_append
  have lens : ∀ x ∈ E, 1 ≤ x.len ∧ x.len ≤ 7 := fun x hx =>
    hK.lens x (List.mem_flatten.mpr ⟨_,mem,by simp [hx]⟩)
  have pw : (rowsEntries (row0 :: E)).Pairwise apart := by
    refine hK.distinct.sublist (entries_sub ?_)
    refine List.Sublist.trans ?_ (List.sublist_flatten_of_mem mem)
    exact List.sublist_append_right _ _
  unfold covS at c
  rw [ev_eq, ev_eq] at c
  rw [← len] at st hq
  obtain ⟨l,hl,s,E',rfl,enc⟩ := cov_ok n (inv0 b) c lens pw ch
    (fun a c e ne => st.up (row0 :: a) c (by rw [e]; rfl) (by simp)) (hT _ hq _ (by
      have := st.big
      exact this))
  refine dead l hl K pre s E' hK hq ?_ enc
  exact st

/-- a number of chains is ruled out by the starts in `L` -/
def Out (M q : Nat) (Q : Nat → Prop) : Prop := ∀ F : List (List R), Counter M F reps → Q F.length → (0:Nat) = q + 1

/-- the bound with `M = 721 + D` seams, once every number of chains is ruled out -/
theorem bound {D : Nat} (hD : D ≤ 48) (one : ∀ F, Counter (721+D) F reps → F.length = 0)
    (word : List (Fin 8)) (covers : SuperpermutationBounds.Covers word) : 46086 + D ≤ word.length := by
  refine lower_conditional D reps reps_apart reps_len reps_cover ?_ word covers
  intro F h
  have ne : F = [] := List.length_eq_zero_iff.mp (one F h)
  subst ne
  have v := h.value 200 440 (fun _ => 0) (fun _ _ _ => rfl) (by
    refine ⟨by omega,?_,?_⟩
    · intro x hx
      have hx : (x.len:Int) ≤ 6 := by exact_mod_cast hx
      simp only [worth, List.map_const', List.sum_replicate, smul_zero, add_zero]
      nlinarith
    · intro x y hx
      have hx : (x.len:Int) + y.len ≤ 6 := by exact_mod_cast hx.1
      simp only [worth, List.map_const', List.sum_replicate, smul_zero, add_zero]
      nlinarith)
  simp [total, useCount] at v
  have : (D:Int) ≤ 48 := by exact_mod_cast hD
  push_cast at v
  omega

end K8
