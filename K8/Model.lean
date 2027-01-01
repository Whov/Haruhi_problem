import K8.Facts
import K8.Rows
import LowerBounds.SBridgeRelabel

/-! The tables are the rows of the 40,320 permutations. -/
namespace K8
open SuperpermLowerBounds Hunter PreimageChain IntervalBound
set_option exponentiation.threshold 40000
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

theorem digs_eq {α : Type} (x : Nat) (F : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → α) :
    digs x F = F (dg x 0) (dg x 1) (dg x 2) (dg x 3) (dg x 4) (dg x 5) (dg x 6) (dg x 7) := by simp only [digs, ev_eq]

theorem dg_def (x i : Nat) : dg x i = cw x / 8^(7-i) % 8 := rfl
theorem dg_lt (x i : Nat) : dg x i < 8 := Nat.mod_lt _ (by decide)

/-- the word number `x` -/
noncomputable def Dg (x : Nat) : List ℕ := [dg x 0 + 1, dg x 1 + 1, dg x 2 + 1, dg x 3 + 1, dg x 4 + 1, dg x 5 + 1, dg x 6 + 1, dg x 7 + 1]

theorem is_ok {y a b c d e f g h : Nat} (q : is y a b c d e f g h = true) (ha : a < 8) (hb : b < 8) (hc : c < 8) (hd : d < 8)
    (he : e < 8) (hf : f < 8) (hg : g < 8) (hh : h < 8) : Dg y = [a+1,b+1,c+1,d+1,e+1,f+1,g+1,h+1] := by
  have q := beq_t.mp q
  have e' : e8 a b c d e f g h = 8*(8*(8*(8*(8*(8*(8*a+b)+c)+d)+e)+f)+g)+h := rfl
  rw [e'] at q
  unfold Dg
  simp only [dg_def, q]
  norm_num
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> omega

theorem cw_Dg {x y : Nat} (hx : cw x < 16777216) (hy : cw y < 16777216) (h : Dg x = Dg y) : cw x = cw y := by
  unfold Dg at h
  simp only [dg_def, List.cons.injEq, and_true] at h
  norm_num at h
  omega

theorem cw_lt (x : Nat) : cw x < 16777216 := by
  have : cw x ≤ 2^24 - 1 := by change Nat.land _ _ ≤ _; exact Nat.and_le_right
  norm_num at this; omega

theorem word_ok {x : Nat} (hx : x < 40320) : IsPermWord 8 (Dg x) := by
  have h := tF x hx
  unfold chkF at h
  rw [digs_eq] at h
  have h := beq_t.mp (and_t.mp (and_t.mp h).1).1
  have sub : Finset.Icc 1 8 ⊆ (Dg x).toFinset := by
    intro j hj
    have hj := Finset.mem_Icc.mp hj
    have t : (255:Nat).testBit (j-1) = true := by
      obtain ⟨a,b⟩ := hj
      interval_cases j <;> decide
    rw [← h] at t
    unfold bit8 at t
    simp only [Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq] at t
    simp only [Dg, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false]
    omega
  have l : (Dg x).toFinset.card ≤ 8 := (Dg x).toFinset_card_le
  have e : Finset.Icc 1 8 = (Dg x).toFinset := Finset.eq_of_subset_of_card_le sub (by simpa using l)
  refine ⟨?_,e.symm⟩
  have c : (Dg x).toFinset.card = (Dg x).length := by rw [← e]; rfl
  rw [List.card_toFinset] at c
  exact List.dedup_eq_self.mp ((List.dedup_sublist _).eq_of_length c)

theorem sor_lt {i : Nat} (hi : i < 40320) : sor i < 40320 := ble_t.mp (and_t.mp (tO i hi)).1

theorem cw_mono {x y : Nat} (hy : y < 40320) (h : x < y) : cw (sor x) < cw (sor y) := by
  induction y with
  | zero => omega
  | succ y ih =>
    have s := (and_t.mp (tO y (by omega))).2
    rcases or_t.mp s with s|s
    · have := beq_t.mp s; omega
    · have s : cw (sor y) < cw (sor (y+1)) := ble_t.mp s
      by_cases e : x = y
      · subst e; exact s
      · exact lt_trans (ih (by omega) (by omega)) s

theorem cw_so {x y : Nat} (hx : x < 40320) (hy : y < 40320) (h : cw (sor x) = cw (sor y)) : x = y := by
  rcases lt_trichotomy x y with a|a|a
  · have := cw_mono hy a; omega
  · exact a
  · have := cw_mono hx a; omega

theorem so_surj {x : Nat} (hx : x < 40320) : ∃ i < 40320, sor i = x := by
  let f : Fin 40320 → Fin 40320 := fun i => ⟨sor i, sor_lt i.2⟩
  have inj : Function.Injective f := by
    intro a b h
    have h := congrArg Fin.val h
    exact Fin.ext (cw_so a.2 b.2 (congrArg cw h))
  obtain ⟨i,h⟩ := (Finite.injective_iff_surjective.mp inj) ⟨x,hx⟩
  exact ⟨i,i.2,congrArg Fin.val h⟩

theorem cw_inj {x y : Nat} (hx : x < 40320) (hy : y < 40320) (h : Dg x = Dg y) : x = y := by
  obtain ⟨i,hi,rfl⟩ := so_surj hx
  obtain ⟨j,hj,rfl⟩ := so_surj hy
  rw [cw_so hi hj (cw_Dg (cw_lt _) (cw_lt _) h)]

noncomputable def ver (x : Fin 40320) : Vtx 8 := ⟨Dg x, word_ok x.2⟩

theorem ver_inj : Function.Injective ver := by
  intro x y h
  exact Fin.ext (cw_inj x.2 y.2 (congrArg Subtype.val h))

theorem ver_bij : Function.Bijective ver := by
  refine (Fintype.bijective_iff_injective_and_card ver).mpr ⟨ver_inj,?_⟩
  rw [Hunter.ProofsRecursion.card_Vtx, Fintype.card_fin]
  decide

/-- number of a vertex -/
noncomputable def ix (v : Vtx 8) : Nat := ((Equiv.ofBijective ver ver_bij).symm v).1

theorem ix_lt (v : Vtx 8) : ix v < 40320 := ((Equiv.ofBijective ver ver_bij).symm v).2
theorem ix_val (v : Vtx 8) : Dg (ix v) = v.val :=
  congrArg Subtype.val ((Equiv.ofBijective ver ver_bij).apply_symm_apply v)
theorem ix_eq {x : Nat} (hx : x < 40320) {v : Vtx 8} (h : Dg x = v.val) : ix v = x :=
  cw_inj (ix_lt v) hx ((ix_val v).trans h.symm)

/-- number of the block of a vertex -/
noncomputable def cl (v : Vtx 8) : Nat := NF.bl (ix v) 0

theorem bl_lt {x : Nat} (hx : x < 40320) (i : Nat) : NF.bl x i < 6732 := by
  have := tabF.id_hi (x/7) (by omega) ((x%7+i)%7) (Nat.mod_lt _ (by decide))
  change idt trF (x/7) ((x%7+i)%7) - 116 < 6732
  omega
theorem cl_lt (v : Vtx 8) : cl v < 6732 := bl_lt (ix_lt v) 0

/-- the eight digits of a vertex -/
theorem eight (v : Vtx 8) : v.val = [dg (ix v) 0 + 1, dg (ix v) 1 + 1, dg (ix v) 2 + 1, dg (ix v) 3 + 1, dg (ix v) 4 + 1, dg (ix v) 5 + 1, dg (ix v) 6 + 1, dg (ix v) 7 + 1] :=
  (ix_val v).symm

theorem tau_ix (v : Vtx 8) : ix (tau2V v) = 7*(ix v/7) + (ix v%7+1)%7 := by
  have b := ix_lt v
  apply ix_eq (by omega)
  have h := tF _ (ix_lt v)
  unfold chkF at h
  rw [digs_eq] at h
  have h := (and_t.mp (and_t.mp h).1).2
  have l := dg_lt (ix v)
  have t := tau2V_iterate_val (by decide) v [_,_,_,_,_,_,_] _ (eight v) 1
  rw [Function.iterate_one] at t
  rw [t]
  exact (is_ok h (l _) (l _) (l _) (l _) (l _) (l _) (l _) (l _)).trans rfl

theorem tau_it (v : Vtx 8) (i : Nat) : ix (tau2V^[i] v) = 7*(ix v/7) + (ix v%7+i)%7 := by
  induction i with
  | zero => rw [Function.iterate_zero, id]; omega
  | succ i ih => rw [Function.iterate_succ_apply', tau_ix, ih]; omega

theorem lsF (v : Vtx 8) (i : Nat) : NF.ls (ix v) i = ix (tau2V^[i] v) := (tau_it v i).symm

theorem blF (v : Vtx 8) (i : Nat) : NF.bl (ix v) i = cl (tau2V^[i] v) := by
  unfold cl
  rw [tau_it]
  change idt trF (ix v/7) ((ix v%7+i)%7) - 116 = idt trF ((7*(ix v/7) + (ix v%7+i)%7)/7) (((7*(ix v/7) + (ix v%7+i)%7)%7+0)%7) - 116
  rw [show (7*(ix v/7) + (ix v%7+i)%7)/7 = ix v/7 by omega, show ((7*(ix v/7) + (ix v%7+i)%7)%7+0)%7 = (ix v%7+i)%7 by omega]

theorem lsB (v : Vtx 8) {i : Nat} (hi : i < 7) : NB.ls (ix (tau2V^[i] v)) i = ix v := by
  rw [tau_it]
  change 7*((7*(ix v/7) + (ix v%7+i)%7)/7) + ((7*(ix v/7) + (ix v%7+i)%7)%7+7-i)%7 = ix v
  omega

theorem blB (x : Nat) (i : Nat) : NB.bl x i = NF.bl (NB.ls x i) 0 := by
  change idt trF (x/7) ((x%7+7-i)%7) - 116 = idt trF ((7*(x/7) + (x%7+7-i)%7)/7) (((7*(x/7) + (x%7+7-i)%7)%7+0)%7) - 116
  rw [show (7*(x/7) + (x%7+7-i)%7)/7 = x/7 by omega, show ((7*(x/7) + (x%7+7-i)%7)%7+0)%7 = (x%7+7-i)%7 by omega]

/-! ### Links -/
/-- the five words that can follow -/
def completions : List ℕ → List (List ℕ)
  | a :: b :: c :: w =>
    [w ++ [a,c,b], w ++ [b,a,c], w ++ [b,c,a], w ++ [c,a,b], w ++ [c,b,a]]
  | _ => []

theorem five_complete {x y : R}
    (w : edge x y = 3) (dis : apart x.lastEntry y.entry) :
    y.entry.val ∈ completions x.exit.val := by
  obtain ⟨a,b,c,t,e,h⟩ := ew_three_cases (by decide : 3 ≤ 8) w
  have diff : y.entry.val ≠ t ++ [a,b,c] := by
    intro bad
    apply dis
    have link : x.lastEntry.val ~r x.exit.val := ⟨7,rfl⟩
    apply link.trans
    rw [e,bad]
    exact ⟨3,List.rotate_append_length_eq [a,b,c] t⟩
  rw [e,completions]
  simpa using h.resolve_left diff

theorem exit_digits (x : R) : x.exit.val = [dg (ix x.lastEntry) 7 + 1, dg (ix x.lastEntry) 0 + 1, dg (ix x.lastEntry) 1 + 1, dg (ix x.lastEntry) 2 + 1,
    dg (ix x.lastEntry) 3 + 1, dg (ix x.lastEntry) 4 + 1, dg (ix x.lastEntry) 5 + 1, dg (ix x.lastEntry) 6 + 1] := by
  have : x.exit.val = x.lastEntry.val.rotate 7 := rfl
  rw [this, eight x.lastEntry]; rfl

theorem scF {x y : R} (w : edge x y = 3) (dis : apart x.lastEntry y.entry) :
    ∃ j < 5, NF.sc (ix x.lastEntry) j = ix y.entry := by
  have m := five_complete w dis
  rw [exit_digits] at m
  have h := tF _ (ix_lt x.lastEntry)
  unfold chkF at h
  rw [digs_eq] at h
  have h := (and_t.mp (and_t.mp h).2).1
  simp only [and_t] at h
  obtain ⟨h0,h1,h2,h3,h4⟩ := h
  have l := dg_lt (ix x.lastEntry)
  have fin : ∀ j < 5, Dg (sct tsF (ix x.lastEntry) j) = y.entry.val → ∃ j < 5, NF.sc (ix x.lastEntry) j = ix y.entry :=
    fun j hj e => ⟨j,hj,(ix_eq (tabF.sc_lt _ (ix_lt _) j hj) e).symm⟩
  simp only [completions, List.mem_cons, List.not_mem_nil, or_false] at m
  rcases m with e|e|e|e|e
  · exact fin 1 (by decide) (by rw [e, is_ok h1 (l _) (l _) (l _) (l _) (l _) (l _) (l _) (l _)]; rfl)
  · exact fin 0 (by decide) (by rw [e, is_ok h0 (l _) (l _) (l _) (l _) (l _) (l _) (l _) (l _)]; rfl)
  · exact fin 2 (by decide) (by rw [e, is_ok h2 (l _) (l _) (l _) (l _) (l _) (l _) (l _) (l _)]; rfl)
  · exact fin 3 (by decide) (by rw [e, is_ok h3 (l _) (l _) (l _) (l _) (l _) (l _) (l _) (l _)]; rfl)
  · exact fin 4 (by decide) (by rw [e, is_ok h4 (l _) (l _) (l _) (l _) (l _) (l _) (l _) (l _)]; rfl)

theorem scB_lt {x : Nat} (hx : x < 40320) {j : Nat} (hj : j < 5) : sct tsB x j < 40320 := by
  have h := tB _ hx
  unfold chkB at h
  rw [digs_eq] at h
  exact ble_t.mp (all_ok (and_t.mp h).2 j hj)

theorem scB {x y : R} (w : edge y x = 3) (dis : apart y.lastEntry x.entry) :
    ∃ j < 5, NB.sc (ix x.entry) j = ix y.lastEntry := by
  have m := five_complete w dis
  rw [exit_digits] at m
  have h := tB _ (ix_lt x.entry)
  unfold chkB at h
  rw [digs_eq] at h
  have h := (and_t.mp h).1
  simp only [and_t] at h
  obtain ⟨h0,h1,h2,h3,h4⟩ := h
  have l := dg_lt (ix x.entry)
  have fin : ∀ j < 5, Dg (sct tsB (ix x.entry) j) = y.lastEntry.val → ∃ j < 5, NB.sc (ix x.entry) j = ix y.lastEntry :=
    fun j hj e => ⟨j,hj,(ix_eq (scB_lt (ix_lt _) hj) e).symm⟩
  simp only [completions, List.mem_cons, List.not_mem_nil, or_false] at m
  rw [eight x.entry] at m
  simp only [List.cons_append, List.nil_append, List.cons.injEq, and_true] at m
  rcases m with e|e|e|e|e
  · refine fin 1 (by decide) ?_
    rw [is_ok h1 (l _) (l _) (l _) (l _) (l _) (l _) (l _) (l _), eight y.lastEntry]; simp only [e]
  · refine fin 0 (by decide) ?_
    rw [is_ok h0 (l _) (l _) (l _) (l _) (l _) (l _) (l _) (l _), eight y.lastEntry]; simp only [e]
  · refine fin 2 (by decide) ?_
    rw [is_ok h2 (l _) (l _) (l _) (l _) (l _) (l _) (l _) (l _), eight y.lastEntry]; simp only [e]
  · refine fin 3 (by decide) ?_
    rw [is_ok h3 (l _) (l _) (l _) (l _) (l _) (l _) (l _) (l _), eight y.lastEntry]; simp only [e]
  · refine fin 4 (by decide) ?_
    rw [is_ok h4 (l _) (l _) (l _) (l _) (l _) (l _) (l _) (l _), eight y.lastEntry]; simp only [e]

/-! ### Blocks -/
/-- the word of block `c` that starts with 1 -/
noncomputable def hd (c : Nat) : Nat := bw (c + 116)

theorem cl_bx (v : Vtx 8) : cl v + 116 = bx (ix v) ∧ bx (ix v) = idt trF (ix v/7) (ix v%7) := by
  have a := tabF.id_lo (ix v/7) (by have := ix_lt v; omega) (ix v%7) (Nat.mod_lt _ (by decide))
  have e : cl v = idt trF (ix v/7) (ix v%7) - 116 := by
    change idt trF (ix v/7) ((ix v%7+0)%7) - 116 = _
    rw [show (ix v%7+0)%7 = ix v%7 by omega]
  have f : bx (ix v) = idt trF (ix v/7) (ix v%7) := rfl
  exact ⟨by rw [e, f]; omega, f⟩

theorem cl_word (v : Vtx 8) : (v.val ~r Dg (hd (cl v))) ∧ dg (hd (cl v)) 0 = 0 ∧ hd (cl v) < 40320 ∧ bx (hd (cl v)) = bx (ix v) := by
  have h := tF _ (ix_lt v)
  unfold chkF at h
  rw [digs_eq] at h
  have h := (and_t.mp (and_t.mp h).2).2
  rw [ev_eq, ev_eq] at h
  have hh : hd (cl v) = bw (bx (ix v)) := by unfold hd; rw [(cl_bx v).1]
  rw [← hh] at h
  obtain ⟨h1,h⟩ := and_t.mp h
  obtain ⟨h1,h2⟩ := and_t.mp h1
  suffices s : (v.val ~r Dg (hd (cl v))) ∧ dg (hd (cl v)) 0 = 0 from ⟨s.1,s.2,ble_t.mp h1,beq_t.mp h2⟩
  have l := dg_lt (ix v)
  have fin : ∀ (n : Nat) (a b c d e f g h : Nat), a = 0 → Dg (hd (cl v)) = [a+1,b+1,c+1,d+1,e+1,f+1,g+1,h+1] → v.val.rotate n = [a+1,b+1,c+1,d+1,e+1,f+1,g+1,h+1] →
      (v.val ~r Dg (hd (cl v))) ∧ dg (hd (cl v)) 0 = 0 := by
    intro n a b c d e f g h ha p q
    refine ⟨⟨n,q.trans p.symm⟩,?_⟩
    have : dg (hd (cl v)) 0 + 1 = a + 1 := by
      unfold Dg at p
      exact (List.cons.inj p).1
    omega
  rw [eight v] at fin
  rw [eight v]
  simp only [or_t, and_t] at h
  rcases h with ⟨o,h⟩|⟨o,h⟩|⟨o,h⟩|⟨o,h⟩|⟨o,h⟩|⟨o,h⟩|⟨o,h⟩|⟨o,h⟩
  · exact fin 0 _ _ _ _ _ _ _ _ (beq_t.mp o) (is_ok h (l _) (l _) (l _) (l _) (l _) (l _) (l _) (l _)) rfl
  · exact fin 1 _ _ _ _ _ _ _ _ (beq_t.mp o) (is_ok h (l _) (l _) (l _) (l _) (l _) (l _) (l _) (l _)) rfl
  · exact fin 2 _ _ _ _ _ _ _ _ (beq_t.mp o) (is_ok h (l _) (l _) (l _) (l _) (l _) (l _) (l _) (l _)) rfl
  · exact fin 3 _ _ _ _ _ _ _ _ (beq_t.mp o) (is_ok h (l _) (l _) (l _) (l _) (l _) (l _) (l _) (l _)) rfl
  · exact fin 4 _ _ _ _ _ _ _ _ (beq_t.mp o) (is_ok h (l _) (l _) (l _) (l _) (l _) (l _) (l _) (l _)) rfl
  · exact fin 5 _ _ _ _ _ _ _ _ (beq_t.mp o) (is_ok h (l _) (l _) (l _) (l _) (l _) (l _) (l _) (l _)) rfl
  · exact fin 6 _ _ _ _ _ _ _ _ (beq_t.mp o) (is_ok h (l _) (l _) (l _) (l _) (l _) (l _) (l _) (l _)) rfl
  · exact fin 7 _ _ _ _ _ _ _ _ (beq_t.mp o) (is_ok h (l _) (l _) (l _) (l _) (l _) (l _) (l _) (l _)) rfl

theorem cl_ne {v w : Vtx 8} (dis : apart v w) : cl v ≠ cl w := by
  intro e
  apply dis
  have a := (cl_word v).1
  rw [e] at a
  exact a.trans (cl_word w).1.symm

theorem same_head {l m : List ℕ} (nd : l.Nodup) (r : l ~r m) (x : ℕ) (hl : l.head? = some x) (hm : m.head? = some x) : l = m := by
  obtain ⟨n,rfl⟩ := r
  cases l with
  | nil => simp at hl
  | cons a t =>
    have ne : 0 < (a::t).length := by simp
    rw [← List.rotate_mod] at hm ⊢
    set k := n % (a::t).length with hk
    have lt : k < (a::t).length := Nat.mod_lt _ ne
    have h0 : ((a::t).rotate k).head? = (a::t)[k]? := by
      rw [List.head?_rotate lt]
    rw [h0] at hm
    have e0 : (a::t)[0]? = some x := by simpa using hl
    have : k = 0 := by
      have := (List.nodup_iff_getElem?_ne_getElem?.mp nd)
      by_contra no
      exact this 0 k (by omega) lt (e0.trans hm.symm)
    rw [this]
    simp

theorem cl_rot {v w : Vtx 8} (h : v.val ~r w.val) : cl v = cl w := by
  have a := cl_word v
  have b := cl_word w
  have e := same_head (word_ok a.2.2.1).1 ((a.1.symm.trans h).trans b.1) 1 (by simp [Dg, a.2.1]) (by simp [Dg, b.2.1])
  have e := cw_inj a.2.2.1 b.2.2.1 e
  have := a.2.2.2
  rw [e, b.2.2.2] at this
  have p := (cl_bx v).1
  have q := (cl_bx w).1
  omega

noncomputable section
/-- is there a block with this number? -/
def isB (c : Nat) : Bool := and (Nat.ble (Nat.succ (bw (Nat.add c 116))) 40320) (Nat.beq (bx (bw (Nat.add c 116))) (Nat.add c 116))
def count (f : Nat → Bool) (n : Nat) : Nat := @Nat.rec (fun _ => Nat) 0 (fun k ih => @Bool.rec (fun _ => Nat) ih (Nat.succ ih) (f k)) n
end

theorem count_eq (f : Nat → Bool) (n : Nat) : count f n = ((List.range n).filter f).length := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.filter_append, List.length_append, ← ih]
    change (@Bool.rec (fun _ => Nat) (count f n) (Nat.succ (count f n)) (f n)) = _
    cases h : f n <;> simp [h]

theorem isB_cl (v : Vtx 8) : isB (cl v) = true := by
  have a := cl_word v
  refine and_t.mpr ⟨ble_t.mpr a.2.2.1,beq_t.mpr ?_⟩
  exact a.2.2.2.trans (cl_bx v).1.symm

set_option maxRecDepth 100000 in
theorem blocks : count isB 6732 = 5040 := by decide +kernel

theorem ix_ver (x : Fin 40320) : ix (ver x) = x := ix_eq x.2 rfl

noncomputable def rep1 (c : Nat) : Vtx 8 := if h : hd c < 40320 then ver ⟨hd c,h⟩ else idVtx 8

theorem rep1_cl {c : Nat} (h : isB c = true) : cl (rep1 c) = c := by
  obtain ⟨a,b⟩ := and_t.mp h
  have a : hd c < 40320 := ble_t.mp a
  have b : bx (hd c) = c + 116 := beq_t.mp b
  have e : rep1 c = ver ⟨hd c,a⟩ := dif_pos a
  have f := (cl_bx (rep1 c)).1
  rw [e, ix_ver] at f
  rw [e]
  change cl _ + 116 = bx (hd c) at f
  omega

/-- one vertex of every block -/
noncomputable def reps : List (Vtx 8) := ((List.range 6732).filter isB).map rep1

theorem reps_cl : reps.map cl = (List.range 6732).filter isB := by
  unfold reps
  rw [List.map_map]
  conv_rhs => rw [← List.map_id ((List.range 6732).filter isB)]
  apply List.map_congr_left
  intro c hc
  exact rep1_cl (List.mem_filter.mp hc).2

theorem reps_len : reps.length = 5040 := by
  unfold reps
  rw [List.length_map, ← count_eq, blocks]

theorem reps_apart : reps.Pairwise apart := by
  have n : (reps.map cl).Nodup := by rw [reps_cl]; exact List.nodup_range.filter _
  unfold List.Nodup at n
  rw [List.pairwise_map] at n
  exact n.imp (fun h k => h (cl_rot k))

theorem reps_cover (v : Vtx 8) : ∃ e ∈ reps, (v : List ℕ) ~r (e : List ℕ) := by
  have m : cl v ∈ reps.map cl := by rw [reps_cl]; exact List.mem_filter.mpr ⟨List.mem_range.mpr (cl_lt v),isB_cl v⟩
  obtain ⟨e,he,h⟩ := List.mem_map.mp m
  refine ⟨e,he,?_⟩
  by_contra no
  exact cl_ne (v := v) (w := e) no h.symm

theorem reps_sum (f : Nat → Int) : (reps.map fun v => f (cl v)).sum = (((List.range 6732).filter isB).map f).sum := by
  rw [← reps_cl, List.map_map]; rfl

end K8
