import K8.Cert

/-! The fairness of the prices, and the stretches in the rest. -/
namespace K8
open SuperpermLowerBounds Hunter PreimageChain IntervalBound
set_option exponentiation.threshold 40000
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

noncomputable section
/-- the prices of the seven blocks of a row, one after another -/
def gt (PR a i : Nat) : Nat := pr PR (idt trF a i)
def rowT (PR a : Nat) : Nat := Nat.add (gt PR a 0) (Nat.add (gt PR a 1) (Nat.add (gt PR a 2) (Nat.add (gt PR a 3) (Nat.add (gt PR a 4) (Nat.add (gt PR a 5) (gt PR a 6))))))
/-- fair prices -/
def fairC (PR kap : Nat) : Bool := all (fun a => ev (rowT PR a) fun t => all (fun j => Nat.ble t (Nat.add kap (gt PR a j))) 7) 5760

/-- the state after a whole row that ends with place `j` -/
def rootS (V kap t a j : Nat) : Nat :=
  Nat.add (Nat.add V (ev a (FM trF))) (Nat.add (Nat.mul (Nat.sub (Nat.add 8191 kap) t) (Nat.pow 2 102)) (Nat.add (Nat.mul 7 a) (Nat.succ j)))

/-- One row: no stretch that starts there is better than `G`; the places not in `ms` are left out. -/
def rootG (PR kap G V ms a : Nat) : Bool :=
  ev (rowT PR a) fun t => or (Nat.ble t kap) (or (Nat.beq (Nat.land V (ev a (FM trF))) 0).not
    (all (fun j => or (Nat.testBit ms j).not (node (pN trF tsF PR kap G) (xN trF tsF PR kap) 1000 (rootS V kap t a j))) 7))

def gapC (PR kap G U lo n : Nat) : Bool :=
  ev (Nat.mul U (Nat.pow 2 116)) fun V => all (fun i => rootG PR kap G V 127 (Nat.add lo i)) n
/-- one place of one row, one part of the search from there -/
def gapP (PR kap G U a j : Nat) (path : List Nat) (m : Nat) : Bool :=
  ev (Nat.mul U (Nat.pow 2 116)) fun V => ev (rowT PR a) fun t => nodeP (pN trF tsF PR kap G) (xN trF tsF PR kap) path m 1000 (rootS V kap t a j)
/-- a row some of whose places are done elsewhere -/
def gapR (PR kap G U a ms : Nat) : Bool := ev (Nat.mul U (Nat.pow 2 116)) fun V => rootG PR kap G V ms a

def rb (a j : Nat) : Nat := idt trF a j - 116
def rm (a : Nat) : Nat := mk (rb a) 6
def rP (PR a : Nat) : Nat := pb PR (rb a 0) + (pb PR (rb a 1) + (pb PR (rb a 2) + (pb PR (rb a 3) + (pb PR (rb a 4) + (pb PR (rb a 5) + pb PR (rb a 6))))))
def rS' (U kap t a j : Nat) : State := ⟨U + rm a, 0, t - kap, 7*a+j⟩
end

theorem gt_eq {PR a j : Nat} (ha : a < 5760) (hj : j < 7) : gt PR a j = pb PR (rb a j) := by
  unfold gt pb rb
  rw [Nat.sub_add_cancel (tabF.id_lo a ha j hj)]
theorem rowT_eq {PR a : Nat} (ha : a < 5760) : rowT PR a = rP PR a := by
  unfold rP
  rw [← gt_eq ha (by decide), ← gt_eq ha (by decide), ← gt_eq ha (by decide), ← gt_eq ha (by decide), ← gt_eq ha (by decide),
    ← gt_eq ha (by decide), ← gt_eq ha (by decide)]
  rfl

def FairOK (PR kap : Nat) : Prop := ∀ a < 5760, ∀ j < 7, rP PR a ≤ kap + pb PR (rb a j)

theorem fairC_ok {PR kap : Nat} (h : fairC PR kap = true) : FairOK PR kap := by
  intro a ha j hj
  have h := all_ok h a ha
  rw [ev_eq] at h
  have h := ble_t.mp (all_ok h j hj)
  rw [rowT_eq ha, gt_eq ha hj] at h
  exact h

theorem all_intro {f : Nat → Bool} {n : Nat} (h : ∀ i < n, f i = true) : all f n = true := by
  induction n with
  | zero => rfl
  | succ n ih => exact and_t.mpr ⟨h n (by omega), ih fun i hi => h i (by omega)⟩

theorem FM_rm {a : Nat} (ha : a < 5760) : FM trF a = rm a * 2^116 := by
  rw [FM_eq]
  have : ∀ e < 7, mk (idt trF a) e = mk (rb a) e * 2^116 := by
    intro e
    induction e with
    | zero =>
      intro _
      change 2^(idt trF a 0) = 2^(idt trF a 0 - 116) * 2^116
      rw [← Nat.pow_add, Nat.sub_add_cancel (tabF.id_lo a ha 0 (by decide))]
    | succ e ih =>
      intro he
      rw [mk, mk, ih (by omega)]
      have : 2^(idt trF a (e+1)) = 2^(rb a (e+1)) * 2^116 := by
        unfold rb
        rw [← Nat.pow_add, Nat.sub_add_cancel (tabF.id_lo a ha (e+1) he)]
      rw [this, ← Nat.shiftLeft_eq, ← Nat.shiftLeft_eq, ← Nat.shiftLeft_eq, Nat.shiftLeft_or_distrib]
  exact this 6 (by decide)

theorem rb_lt {a j : Nat} (ha : a < 5760) (hj : j < 7) : rb a j < 6732 := by
  have := tabF.id_hi a ha j hj
  unfold rb; omega
theorem rm_lt {a : Nat} (ha : a < 5760) : rm a < 2^6732 := mk_lt fun j hj => rb_lt ha (by omega)

theorem pb_le (PR c : Nat) : pb PR c ≤ 4095 := pr_le _ _

section
variable {PR kap : Nat} (fa : FairOK PR kap)
include fa
theorem rP_le {a : Nat} (ha : a < 5760) : rP PR a ≤ kap + 4095 := by
  have := fa a ha 0 (by decide)
  have := pb_le PR (rb a 0)
  omega

/-! ### Rows and words -/
omit fa in
theorem bl_rb {x : Nat} (i : Nat) : NF.bl x i = rb (x/7) ((x%7+i)%7) := rfl

omit fa in
theorem ps_row {x : Nat} : ps PR (NF.bl x) 6 = rP PR (x/7) := by
  have lt : x%7 < 7 := Nat.mod_lt _ (by decide)
  simp only [ps, bl_rb]
  unfold rP
  generalize x%7 = p at lt ⊢
  interval_cases p <;> simp <;> ring

theorem small_of (hk : kap ≤ 8000) : Small NF PR := by
  intro y hy
  rw [ps_row]
  have := rP_le fa (a := y/7) (by omega)
  omega

theorem hsF (v : Vtx 8) : ps PR (NF.bl (ix v)) 6 ≤ kap + 4095 := by
  rw [ps_row]; exact rP_le fa (by have := ix_lt v; omega)

theorem hsB (v : Vtx 8) : ps PR (NB.bl (ix v)) 6 ≤ kap + 4095 := by
  have e : ps PR (NB.bl (ix v)) 6 = rP PR (ix v/7) := by
    have lt : ix v%7 < 7 := Nat.mod_lt _ (by decide)
    have q : ∀ i, NB.bl (ix v) i = rb (ix v/7) ((ix v%7+7-i)%7) := fun _ => rfl
    simp only [ps, q]
    unfold rP
    generalize ix v%7 = p at lt ⊢
    interval_cases p <;> simp <;> ring
  rw [e]; exact rP_le fa (by have := ix_lt v; omega)

theorem rootS_eq {U a j : Nat} (ha : a < 5760) (h : kap < rP PR a) :
    rootS (Nat.mul U (Nat.pow 2 116)) kap (rP PR a) a j = (rS' U kap (rP PR a) a j).code := by
  have := rP_le fa ha
  unfold rootS
  rw [ev_eq, FM_rm ha]
  change (U * 2^116 + rm a * 2^116) + ((8191 + kap - rP PR a) * 2^102 + (7*a + (j+1))) = _
  unfold rS' State.code
  dsimp only
  have e : 8191 + kap - rP PR a = 8191 - (rP PR a - kap) := by omega
  rw [e]
  norm_num
  omega

theorem rS_fits {U a j : Nat} (ha : a < 5760) (hj : j < 7) (hU : U < 2^6732) (dis : U &&& rm a = 0) :
    (rS' U kap (rP PR a) a j).Fits := by
  have := rP_le fa ha
  refine ⟨?_,?_,?_,?_⟩
  · change U + rm a < _
    rw [add_or _ _ dis]; exact Nat.or_lt_two_pow hU (rm_lt ha)
  · change 0 < _; positivity
  · change rP PR a - kap ≤ _; omega
  · change 7*a+j < _; omega
end

/-- what is proved about a row -/
def RingOK (PR kap G U a : Nat) : Prop :=
  kap < rP PR a → U &&& rm a = 0 → ∀ j < 7, Good NF (ruleN PR kap G) (rS' U kap (rP PR a) a j)

section
variable {PR kap G U a : Nat} (fa : FairOK PR kap) (hk : kap ≤ 8000) (hG : G ≤ 8000) (hU : U < 2^6732) (ha : a < 5760)
include fa hk hG hU ha

theorem root_good {j : Nat} (hj : j < 7) (big : kap < rP PR a) (dis : U &&& rm a = 0)
    (g : node (pN trF tsF PR kap G) (xN trF tsF PR kap) 1000 (rootS (Nat.mul U (Nat.pow 2 116)) kap (rP PR a) a j) = true) :
    Good NF (ruleN PR kap G) (rS' U kap (rP PR a) a j) := by
  rw [rootS_eq fa ha big] at g
  exact node_good (setN hk hG (small_of fa hk)).abs (rS_fits fa ha hj hU dis) g

theorem rootG_ok {ms : Nat} (yes : rootG PR kap G (Nat.mul U (Nat.pow 2 116)) ms a = true)
    (rest : ∀ j < 7, Nat.testBit ms j = false → kap < rP PR a → U &&& rm a = 0 → Good NF (ruleN PR kap G) (rS' U kap (rP PR a) a j)) :
    RingOK PR kap G U a := by
  intro big dis j hj
  unfold rootG at yes
  rw [ev_eq, ev_eq, rowT_eq ha] at yes
  have yes := (or_t.mp yes).resolve_left (fun q => by have := ble_t.mp q; omega)
  have z : Nat.land (Nat.mul U (Nat.pow 2 116)) (FM trF a) = 0 := by
    rw [FM_rm ha]
    change (U * 2^116) &&& (rm a * 2^116) = 0
    rw [← Nat.shiftLeft_eq, ← Nat.shiftLeft_eq, ← Nat.shiftLeft_and_distrib, dis, Nat.zero_shiftLeft]
  have yes := (or_t.mp yes).resolve_left (by rw [z]; decide)
  have g := all_ok yes j hj
  rcases Bool.eq_false_or_eq_true (Nat.testBit ms j) with b|b
  swap
  · exact rest j hj b big dis
  · exact root_good fa hk hG hU ha hj big dis ((or_t.mp g).resolve_left (by rw [b]; decide))

theorem gapR_ok {ms : Nat} (yes : gapR PR kap G U a ms = true)
    (rest : ∀ j < 7, Nat.testBit ms j = false → kap < rP PR a → U &&& rm a = 0 → Good NF (ruleN PR kap G) (rS' U kap (rP PR a) a j)) :
    RingOK PR kap G U a := by
  unfold gapR at yes
  rw [ev_eq] at yes
  exact rootG_ok fa hk hG hU ha yes rest

omit hk hG hU in
theorem gapP_eq {j : Nat} {path : List Nat} {m : Nat} (yes : gapP PR kap G U a j path m = true) (big : kap < rP PR a) :
    nodeP (pN trF tsF PR kap G) (xN trF tsF PR kap) path m 1000 (rS' U kap (rP PR a) a j).code = true := by
  unfold gapP at yes
  rw [ev_eq, ev_eq, rowT_eq ha] at yes
  rw [← rootS_eq fa ha big]
  exact yes
end

theorem gapC_ok {PR kap G U lo n : Nat} (fa : FairOK PR kap) (hk : kap ≤ 8000) (hG : G ≤ 8000) (hU : U < 2^6732) (hn : lo + n ≤ 5760)
    (yes : gapC PR kap G U lo n = true) : ∀ r, lo ≤ r → r < lo + n → RingOK PR kap G U r := by
  intro r h1 h2
  unfold gapC at yes
  rw [ev_eq] at yes
  have y := all_ok yes (r-lo) (by omega)
  rw [show Nat.add lo (r-lo) = r by change lo + (r-lo) = r; omega] at y
  refine rootG_ok fa hk hG hU (by omega) y ?_
  intro j hj b
  exfalso
  interval_cases j <;> exact absurd b (by decide)

theorem row_of (v : Vtx 8) : mk (NF.bl (ix v)) 6 = rm (ix v/7) ∧ (∀ i, cl (tau2V^[i] v) = rb (ix v/7) ((ix v%7+i)%7)) := by
  refine ⟨?_, fun i => by rw [← blF]; rfl⟩
  apply Nat.eq_of_testBit_eq
  intro q
  rw [Bool.eq_iff_iff]
  unfold rm
  rw [mk_bit, mk_bit]
  constructor
  · rintro ⟨i,_,e⟩; exact ⟨(ix v%7+i)%7,by omega,e⟩
  · rintro ⟨i,hi,e⟩
    refine ⟨(i+7-ix v%7)%7,by omega,?_⟩
    rw [bl_rb, ← e]
    congr 1
    omega

theorem gn_row (PR : Nat) (x : R) : x.entries.map (gn PR) = (List.range x.len).map fun i => gn PR (tau2V^[i] x.entry) := by
  simp only [NRow.entries, List.map_map, Function.comp_def]

theorem row_sum (PR : Nat) (v : Vtx 8) : ((List.range 7).map fun i => gn PR (tau2V^[i] v)).sum = (rP PR (ix v/7) : Int) := by
  have lt : ix v%7 < 7 := Nat.mod_lt _ (by decide)
  simp only [gn, (row_of v).2]
  unfold rP
  generalize ix v%7 = p at lt ⊢
  interval_cases p <;> simp [List.range_succ] <;> ring

theorem fair_six {PR kap : Nat} (fa : FairOK PR kap) (v : Vtx 8) :
    ((List.range 6).map fun i => gn PR (tau2V^[i] v)).sum ≤ kap := by
  have s := row_sum PR v
  have f := fa (ix v/7) (by have := ix_lt v; omega) ((ix v%7+6)%7) (Nat.mod_lt _ (by decide))
  rw [List.range_succ, List.map_append, List.sum_append] at s
  have e : gn PR (tau2V^[6] v) = (pb PR (rb (ix v/7) ((ix v%7+6)%7)) : Int) := by unfold gn; rw [(row_of v).2]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Int.add_zero, e] at s
  omega

theorem fair_all {PR kap : Nat} (fa : FairOK PR kap) :
    Fair Solo Pair (fun x : R => (x.entries.map (gn PR)).sum) kap := by
  have nn : ∀ v, 0 ≤ gn PR v := fun v => Int.natCast_nonneg _
  refine ⟨Int.natCast_nonneg _,?_,?_⟩
  · intro x hx
    dsimp only
    rw [gn_row]
    refine le_trans ?_ (fair_six fa x.entry)
    have hx : x.len ≤ 6 := hx
    have : List.range 6 = List.range x.len ++ (List.range (6-x.len)).map (x.len + ·) := by
      rw [← List.range_add, Nat.add_sub_cancel' hx]
    rw [this, List.map_append, List.sum_append]
    have : 0 ≤ (((List.range (6-x.len)).map (x.len + ·)).map fun j => gn PR (tau2V^[j] x.entry)).sum := by
      apply List.sum_nonneg
      intro w hw
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp hw
      exact nn _
    omega
  · intro x y hx
    obtain ⟨hl,he⟩ := hx
    dsimp only
    rw [gn_row, gn_row]
    refine le_trans ?_ (fair_six fa x.entry)
    have : List.range 6 = List.range x.len ++ ((List.range (6-x.len-y.len)).map (x.len + ·) ++
        (List.range y.len).map ((6 - y.len) + ·)) := by
      have e1 : List.range 6 = List.range (6-y.len) ++ (List.range y.len).map ((6-y.len) + ·) := by
        rw [← List.range_add]; congr 1; omega
      have e2 : List.range (6-y.len) = List.range x.len ++ (List.range (6-x.len-y.len)).map (x.len + ·) := by
        rw [← List.range_add]; congr 1; omega
      rw [← List.append_assoc, ← e2, ← e1]
    rw [this, List.map_append, List.map_append, List.sum_append, List.sum_append]
    have n : 0 ≤ (((List.range (6-x.len-y.len)).map (x.len + ·)).map fun j => gn PR (tau2V^[j] x.entry)).sum := by
      apply List.sum_nonneg
      intro w hw
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp hw
      exact nn _
    have m : ((List.range y.len).map ((6 - y.len) + ·)).map (fun j => gn PR (tau2V^[j] x.entry)) =
        (List.range y.len).map fun j => gn PR (tau2V^[j] y.entry) := by
      rw [List.map_map]
      apply List.map_congr_left
      intro j _
      simp only [Function.comp_def]
      rw [he, ← Function.iterate_add_apply, Nat.add_comm j]
    rw [m]
    omega

/-- a stretch of the rest all of whose starts are positive scores at most `G` -/
theorem stretch {PR kap G U : Nat} (hG : G ≤ 4096) (fa : FairOK PR kap) (ok : ∀ r < 5760, RingOK PR kap G U r) {L : List R}
    (h : Loose U (fun _ => False) L) (ch : List.IsChain (fun x y => edge x y = 3) L)
    (fo : ∀ x t, L = x :: t → Follows fwd x t)
    (pos : ∀ a b, L = a ++ b → a ≠ [] → 0 < total' (score PR kap) a) : total' (score PR kap) L ≤ G := by
  cases L with
  | nil => simp [total']
  | cons x t =>
    have hx := h.lens x (by simp)
    have p := pos [x] t rfl (by simp)
    rw [total_one] at p
    have fr := fair_all fa
    have full : x.len = 7 := by
      by_contra no
      have := fr.2.1 x (by change x.len ≤ 6; omega)
      dsimp only at this
      unfold score at p
      omega
    have hr : ix x.entry/7 < 5760 := by have := ix_lt x.entry; omega
    have e1 := (row_of x.entry).1
    set r := ix x.entry/7 with hrr
    have sc : (x.entries.map (gn PR)).sum = rP PR r := by
      rw [gn_row, full]
      exact row_sum PR x.entry
    unfold score at p
    rw [sc] at p
    have big : kap < rP PR r := by omega
    have rbt := row_bit (d := fwd) hx.1 hx.2
    change ∀ j, (mk (NF.bl (ix x.entry)) (x.len-1)).testBit j = true ↔ _ at rbt
    rw [full, show 7-1 = 6 from rfl, e1] at rbt
    have dis : U &&& rm r = 0 := by
      apply Nat.eq_of_testBit_eq
      intro i
      rw [Nat.testBit_and, Nat.zero_testBit]
      by_contra no
      simp only [Bool.not_eq_false, Bool.and_eq_true] at no
      obtain ⟨a,ha,e⟩ := (rbt i).mp no.2
      have := h.free x (by simp) a ha
      rw [e, no.1] at this
      contradiction
    have g := ok r hr big dis ((ix x.entry%7+6)%7) (Nat.mod_lt _ (by decide))
    have w := walk (d := fwd) (r := ruleN PR kap G) (U := U) hG (hsF fa) t (x := x) (s := rS' U kap (rP PR r) r ((ix x.entry%7+6)%7)) (O := fun _ => False) hx.1 g
      (by
        have := fwd.ls_ok x hx.1 hx.2
        rw [full] at this
        exact this)
      (by
        intro v hv
        have hv : (U + rm r).testBit (cl v) = true := hv
        rw [add_or _ _ dis, Nat.testBit_or, Bool.or_eq_true] at hv
        rcases hv with q|q
        · exact Or.inl q
        · obtain ⟨a,ha,e⟩ := (rbt _).mp q
          exact Or.inr ⟨a,Or.inl ha,fun k => cl_ne k e⟩)
      h.tail (fo x t rfl)
      (by
        have : ∀ L : List R, Uok (ruleN PR kap G) 0 L := by
          intro L
          induction L with
          | nil => rfl
          | cons y t ih => exact ⟨rfl, ih⟩
        exact this t)
      (by
        intro a b hab ne
        left
        have := pos (x::a) b (by rw [hab]; rfl) (by simp)
        have c : total' (score PR kap) (x::a) = score PR kap x + total' (score PR kap) a := by simp [total']
        rw [c] at this
        have e : score PR kap x = -(kap:Int) + rP PR r := by unfold score; rw [sc]
        rw [e] at this
        change 0 < ((rP PR r - kap : Nat) : Int) + total' (score PR kap) a
        omega)
      (Or.inl fun _ => rfl)
    have c : total' (score PR kap) (x::t) = score PR kap x + total' (score PR kap) t := by simp [total']
    have e : score PR kap x = -(kap:Int) + rP PR r := by unfold score; rw [sc]
    rw [c, e]
    change ((rP PR r - kap : Nat) : Int) + total' (score PR kap) t ≤ (G:Int) at w
    omega
end K8
