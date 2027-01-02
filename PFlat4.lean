import PFlat3

/-! The loop with a memory is right: the induction. -/
set_option linter.all false
set_option linter.deprecated false
namespace Priced
open CoverToChains SuperpermLowerBounds Hunter PreimageChain IntervalBound

variable {F : Net} {S : Quick} {n : Nat} {s₀ : ByteArray}

theorem top_pop2 {st : Array Nat} {a b : Nat} {l : List Nat} (h : st.toList.reverse = a :: b :: l) :
    at64 st (st.size-1) = a.toUInt64 ∧ at64 st (st.size-2) = b.toUInt64 ∧ st.pop.pop.toList.reverse = l := by
  have e : st = (l.reverse.toArray.push b).push a := by
    apply Array.ext'
    have := congrArg List.reverse h
    simpa using this
  subst e
  refine ⟨?_,?_,by simp⟩
  · unfold at64; simp
  · unfold at64
    simp only [Array.size_push]
    rw [dif_pos (by omega)]
    congr 1
    rw [Array.getElem_push_lt (by simp only [Array.size_push]; omega)]
    simp

/-- After two rows the table names a used block of the next row. -/
theorem Inv8.cap (Q : QFacts F S n) {base kap top : Nat} {R : Nat → Rw} {d x z j sl low : Nat} {h ju : UInt64} {l : List Nat} {tb : Array Nat} {dp s : ByteArray}
    (I : Inv8 F n s₀ base kap top R d x z h.toNat j sl low l tb dp s) (hj : ju.toNat = j) (j5 : j < 5) {y : Nat} (hy : y = at' F.suc (5*x+j)) {low' : Nat}
    (h1 : d ≤ 2 → low' = 0) (h2 : low' ≤ d-2) :
    ((at64 S.cap (tagOf h).toNat >>> (3*ju)) &&& 7).toNat = 7 ∨ ∀ s, Cls F s₀ R low' d s →
      look s (at' F.blk (7*y + ((at64 S.cap (tagOf h).toNat >>> (3*ju)) &&& 7).toNat)) = 0 := by
  by_cases c7 : ((at64 S.cap (tagOf h).toNat >>> (3*ju)) &&& 7).toNat = 7
  · exact Or.inl c7
  refine Or.inr fun s cl => ?_
  obtain ⟨d1,pa,h7⟩ := I.com.st.c.resolve_left (by have := I.d1; omega)
  have rg := I.com.rows.rg (d-1) (by omega)
  have dg := pa.dig 0 (by omega) (by omega)
  rw [Nat.sub_zero] at dg
  have sm := Q.small
  have tn := tag_nat h
  have yn : (R (d-1)).y.toUInt64.toNat = (R (d-1)).y := Nat.mod_eq_of_lt (by omega)
  have row : ∀ i ≤ (R (d-1)).e, look s (at' F.blk (7*(R (d-1)).y.toUInt64.toNat+i)) = 0 := by
    rw [yn]; exact cl.2 (d-1) (by omega) (by omega)
  obtain ⟨tag,ht,tt⟩ : ∃ tag : UInt64, Tag F n (R (d-1)).y.toUInt64 tag s ∧ tag.toNat + (R (d-1)).e = (tagOf h).toNat := by
    by_cases q : d = 1
    · refine ⟨245,Or.inl rfl,?_⟩
      have := h7 q
      rw [tn, dg]
      rw [dig_zero] at dg
      rw [dig_one]
      change 245 + _ = _
      omega
    · have rg2 := I.com.rows.rg (d-2) (by omega)
      have dg2 := pa.dig 1 (by omega) (by omega)
      have lk := I.com.rows.link (d-2) (by omega)
      rw [show d-1-1 = d-2 by omega] at dg2
      rw [show d-2+1 = d-1 by omega] at lk
      have tl : (35*(R (d-2)).e + 7*(R (d-1)).j).toUInt64.toNat = 35*(R (d-2)).e + 7*(R (d-1)).j := Nat.mod_eq_of_lt (by omega)
      refine ⟨(35*(R (d-2)).e + 7*(R (d-1)).j).toUInt64,Or.inr ⟨(R (d-2)).y,rg2.1,(R (d-2)).e,rg2.2.2,(R (d-1)).j,rg.2.1,tl,?_,?_⟩,?_⟩
      · rw [yn]; exact lk
      · exact cl.2 (d-2) (by omega) (by omega)
      · rw [tl, tn, dg, dg2]; omega
  have := cap_state Q (by rw [yn]; exact rg.1) ht rg.2.2 row j j5
  rw [tt, yn, u64_nat, ← hj, u64_nat, hj] at this
  have xe : at' F.lst (7*(R (d-1)).y+(R (d-1)).e) = x := pa.x
  rw [xe, ← hy] at this
  exact this.resolve_left c7

theorem flat_ok (Q : QFacts F S n) (inj : Inj F n) (dis : ∀ y < n, ∀ e < 7, ∀ i < e, at' F.blk (7*y+i) ≠ at' F.blk (7*y+e))
    {base kap top : UInt64} (hb : base.toNat ≤ 1000) (ht : top.toNat < 8192) (kt : kap.toNat ≤ top.toNat) (hG : top.toNat - kap.toNat < 4096)
    (fuel : Nat) : ∀ (st tb : Array Nat) (dp s : ByteArray) (x z h d j sl low y e v w : UInt64),
      ((e = 8 ∧ ∃ R, Inv8 F n s₀ base.toNat kap.toNat top.toNat R d.toNat x.toNat z.toNat h.toNat j.toNat sl.toNat low.toNat
          st.toList.reverse tb dp s) ∨
        ∃ R, Inv0 F S n s₀ base.toNat kap.toNat top.toNat R d.toNat x.toNat z.toNat h.toNat j.toNat sl.toNat low.toNat y.toNat e.toNat v.toNat w
          st.toList.reverse tb dp s) →
      bad (flat S (needOf F base.toNat kap.toNat n s₀) s₀ base kap top fuel st tb dp s x z h d j sl low y e v w) = false →
      ∀ y < n, Row0 F base.toNat kap.toNat ((top.toNat:Int)-kap.toNat) y 0 s₀ := by
  have small := Q.small
  induction fuel with
  | zero => intro st tb dp s x z h d j sl low y e v w _ h; simp [flat, bad] at h
  | succ fuel ih =>
    intro st tb dp s x z h d j sl low y e v w inv ok
    rw [flat] at ok
    try dsimp only at ok
    rcases inv with ⟨rfl,R,I⟩ | ⟨R,I⟩
    · -- at a state
      rw [if_pos (by decide)] at ok
      have hx := I.com.st.hx
      have d1 := I.d1
      have hd := I.com.hd
      have zs := I.com.zs
      have hl := I.com.hl
      by_cases hj : j < 5
      · rw [if_pos hj] at ok
        have hj' : j.toNat < 5 := UInt64.lt_iff_toNat_lt.mp hj
        have ny := nxt_ok Q hx hj'
        have yl := Q.suc _ hx _ hj'
        rw [← ny] at yl
        generalize nxtQ S x j = y1 at *
        have j1 : (j+1).toNat = j.toNat+1 := by simp only [UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_div, UInt64.toNat_mod, UInt64.reduceToNat, UInt64.toNat_sub]; omega
        have slk : ∀ r : UInt64, r.toNat ≤ 255 → z/16 < r → (mn sl (16*r-1-z)).toNat = min sl.toNat (16*r.toNat-1-z.toNat) ∧ z.toNat/16 < r.toNat := by
          intro r hr h
          have h := UInt64.lt_iff_toNat_lt.mp h
          rw [UInt64.toNat_div] at h
          change z.toNat/16 < _ at h
          refine ⟨?_,h⟩
          rw [mn_nat]; congr 1; simp only [UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_div, UInt64.toNat_mod, UInt64.reduceToNat, UInt64.toNat_sub]; omega
        have rb : ∀ p, (byte (needOf F base.toNat kap.toNat n s₀) p).toNat ≤ 255 := by
          intro p; rw [byte_eq, UInt8.toNat_toUInt64]; have := UInt8.toNat_lt (look (needOf F base.toNat kap.toNat n s₀) p); omega
        by_cases c1 : z/16 < byte (needOf F base.toNat kap.toNat n s₀) (8*y1.toNat+7)
        · rw [if_pos c1] at ok
          obtain ⟨a,b⟩ := slk _ (rb _) c1
          refine ih _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (Or.inl ⟨rfl,R,?_⟩) ok
          rw [a, j1]
          exact ⟨I.com.next d1 (by omega) (le_refl _) (by
            rw [← ny]; exact skip_ok yl (by omega) b (by omega) (Or.inl rfl)),d1,by omega,I.arr,I.rt⟩
        · rw [if_neg c1] at ok
          have cp : ∀ low', (d.toNat ≤ 2 → low' = 0) → low' ≤ d.toNat-2 → _ := fun low' => I.cap Q rfl hj' ny (low' := low')
          have c8 := and7 (at64 S.cap (tagOf h).toNat >>> (3*j))
          generalize ((at64 S.cap (tagOf h).toNat >>> (3*j)) &&& 7).toNat = c at *
          by_cases c2 : z/16 < byte (needOf F base.toNat kap.toNat n s₀) (8*y1.toNat+c)
          · rw [if_pos c2] at ok
            obtain ⟨a,b⟩ := slk _ (rb _) c2
            have lo : (if d ≤ 2 then 0 else mn low (d-2)).toNat = if d.toNat ≤ 2 then 0 else min low.toNat (d.toNat-2) := by
              by_cases q : d ≤ 2
              · rw [if_pos q, if_pos (show d.toNat ≤ 2 from UInt64.le_iff_toNat_le.mp q)]; rfl
              · have q' : ¬ d.toNat ≤ 2 := fun h => q (UInt64.le_iff_toNat_le.mpr h)
                rw [if_neg q, if_neg q', mn_nat]; congr 1; simp only [UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_div, UInt64.toNat_mod, UInt64.reduceToNat, UInt64.toNat_sub]; omega
            refine ih _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (Or.inl ⟨rfl,R,?_⟩) ok
            rw [a, j1, lo]
            have cp' := cp (if d.toNat ≤ 2 then 0 else min low.toNat (d.toNat-2)) (fun h => if_pos h) (by split <;> omega)
            exact ⟨I.com.next d1 (by omega) (by split <;> omega) (by
              rw [← ny]; exact skip_ok yl c8 b (by omega) cp'),d1,by omega,I.arr,I.rt⟩
          · rw [if_neg c2] at ok
            exact ih _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (Or.inr ⟨R,I.enter Q hj' kt ny⟩) ok
      · rw [if_neg hj] at ok
        have hj' : ¬ j.toNat < 5 := fun h => hj (UInt64.lt_iff_toNat_lt.mpr h)
        obtain ⟨d0,pa,_⟩ := I.com.st.c.resolve_left (by omega)
        have mm : (if low < d then d - low else 1).toNat = if low.toNat < d.toNat then d.toNat - low.toNat else 1 := by
          by_cases q : low < d
          · rw [if_pos q, if_pos (UInt64.lt_iff_toNat_lt.mp q)]
            exact UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr hl)
          · rw [if_neg q, if_neg (fun h => q (UInt64.lt_iff_toNat_lt.mpr h))]; rfl
        generalize (if low < d then d - low else 1) = m at *
        have m1 : 1 ≤ m.toNat ∧ m.toNat ≤ d.toNat ∧ d.toNat - m.toNat ≤ low.toNat := by rw [mm]; split <;> omega
        have M : Mem F n s₀ base.toNat kap.toNat ((top.toNat:Int)-kap.toNat)
            (if m ≤ 8 then store tb (place x h) (mkWord (z+sl) m h) else tb) := by
          by_cases q : m ≤ 8
          · rw [if_pos q]
            have q' : m.toNat ≤ 8 := UInt64.le_iff_toNat_le.mp q
            have za : (z+sl).toNat = z.toNat+sl.toNat := by simp only [UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_div, UInt64.toNat_mod, UInt64.reduceToNat, UInt64.toNat_sub]; omega
            obtain ⟨w1,w2,w3⟩ := mk_word (z := z+sl) (m := m) (h := h) (by omega) m1.1 q' I.com.st.hh
            refine I.com.mem.store (by omega) ?_
            rw [w1, w2, w3, za]
            exact ⟨store_ok inj I.com.rows pa m1.1 q' m1.2.1 m1.2.2 (by push_cast; exact I.good hj'),by omega⟩
          · rw [if_neg q]; exact I.com.mem
        generalize (if m ≤ 8 then store tb (place x h) (mkWord (z+sl) m h) else tb) = tb' at *
        obtain ⟨x',v',z',sl',low',h',j',e',y',t,a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11⟩ := I.leave Q hj' kt M
        obtain ⟨p1,p2,p3⟩ := top_pop2 a1
        obtain ⟨f1,f2,f3⟩ := fr_a a6 a7 a8
        obtain ⟨g1,g2,g3,g4,g5⟩ := fr_b (x := x') (v := v') (z := z') (sl := sl') (low := low') (by omega) (by omega) (by omega) (by omega) (by omega)
        rw [p1, p2, f1, f2, f3, g1, g2, g3, g4, g5] at ok
        have e1 : (e'+1).toNat = e'.toNat+1 := by simp only [UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_div, UInt64.toNat_mod, UInt64.reduceToNat, UInt64.toNat_sub]; omega
        have dd : (d-1).toNat = d.toNat-1 := by simp only [UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_div, UInt64.toNat_mod, UInt64.reduceToNat, UInt64.toNat_sub]; omega
        have yy : (if (d == 1) = true then x' else nxtQ S x' j').toNat = y' := by
          by_cases q : d = 1
          · rw [if_pos (by rw [q]; rfl)]; exact (a9 (by rw [q]; rfl)).symm
          · have q' : d.toNat ≠ 1 := fun h => q (UInt64.toNat_inj.mp h)
            rw [if_neg (by simpa using q), nxt_ok Q a2 a7]; exact (a10 (by omega)).symm
        generalize (if (d == 1) = true then x' else nxtQ S x' j') = yu at *
        subst yy
        have yn : yu.toNat < n := by
          by_cases q : d.toNat - 1 = 0
          · rw [a9 q]; exact a2
          · rw [a10 (by omega)]; exact Q.suc _ a2 _ a7
        have wd := Q.word _ yn (e'+1).toNat (by omega)
        rw [u64_nat, u64_nat, e1] at wd
        refine ih _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (Or.inr ⟨R,?_⟩) ok
        rw [p3, e1, dd, mn_nat, mn_nat]
        exact a11 _ wd
    · -- in a row
      have he := I.he
      have hy := I.hy
      have hd := I.com.hd
      have zs := I.com.zs
      have hl := I.com.hl
      have hv := I.vt
      have hj := I.hj
      rw [if_neg (by rw [beq_iff_eq]; intro c; rw [c] at he; exact absurd he (by decide))] at ok
      have j1 : (j+1).toNat = j.toNat+1 := by simp only [UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_div, UInt64.toNat_mod, UInt64.reduceToNat, UInt64.toNat_sub]; omega
      by_cases t0 : (if (e == 7) = true then 0 else look64 s (w &&& 8191)) == 0
      · rw [if_pos t0] at ok
        obtain ⟨bs,bl⟩ := backQ_ok Q hy he I.arr.ss
        have A : ∀ y', ArrI F s₀ R d.toNat y' 0 (backQ S s₀ y e s) dp := fun y' => I.arr.undo bs fun c => by
          rcases bl c with ⟨p,q⟩ | q
          · exact Or.inl ⟨p,q⟩
          · exact Or.inr q
        generalize backQ S s₀ y e s = s1 at *
        have dead : ∀ low' : Nat, (e.toNat < 7 → low' ≤ (look dp (w &&& 8191).toNat).toNat) →
            e.toNat = 7 ∨ ∀ s, Cls F s₀ R low' d.toNat s → look s (at' F.blk (7*y.toNat+e.toNat)) = 0 := by
          intro low' h1
          by_cases e7 : e.toNat = 7
          · exact Or.inl e7
          · right
            have e7 : e.toNat < 7 := by omega
            have ne : (e == 7) = false := by
              rw [beq_eq_false_iff_ne]; intro c; rw [c] at e7; exact absurd e7 (by decide)
            have ws := (word_step e7 I.wd).1
            rw [ne, if_neg (by simp), look64_eq, zero64, ws] at t0
            rw [ws] at h1
            exact I.arr.dead hy dis e7 (by simpa using t0) (h1 e7)
        by_cases d0 : (d == 0) = true
        · rw [if_pos d0] at ok
          have d0' : d.toNat = 0 := by rw [beq_iff_eq.mp d0]; rfl
          obtain ⟨_,z0,_,_⟩ := I.com.st.c.resolve_right (by omega)
          have done : Row0 F base.toNat kap.toNat ((top.toNat:Int)-kap.toNat) y.toNat 0 s₀ :=
            row_done I.b (by
              rcases dead 0 (fun _ => Nat.zero_le _) with q | q
              · exact Or.inl q
              · exact Or.inr fun s c => q s (by rw [d0'] at c ⊢; exact ⟨c.1,fun i _ hi => absurd hi (Nat.not_lt_zero _)⟩))
              s₀ ⟨fun _ => Or.inl rfl,fun i _ hi => absurd hi (by omega)⟩ 0 (by omega)
          have rt := I.rt
          unfold Rt at rt
          rw [d0'] at rt
          simp only [if_true] at rt
          by_cases y0 : (y == 0) = true
          · have y0' : y.toNat = 0 := by rw [beq_iff_eq.mp y0]; rfl
            intro y' hy'
            by_cases q : y' = 0
            · rw [q, ← y0']; exact done
            · exact rt y' hy' (by omega)
          · rw [if_neg y0] at ok
            have y0' : y.toNat ≠ 0 := fun h => y0 (by rw [beq_iff_eq]; exact UInt64.toNat_inj.mp h)
            have yy : (y-1).toNat = y.toNat-1 := by simp only [UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_div, UInt64.toNat_mod, UInt64.reduceToNat, UInt64.toNat_sub]; omega
            refine ih _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (Or.inr ⟨R,?_⟩) ok
            have stk := I.com.stk
            rw [d0'] at stk
            have A := A (y.toNat-1)
            rw [d0'] at A
            rw [yy]
            exact {
              com := {
                rows := ⟨fun i hi => absurd hi (Nat.not_lt_zero _),fun i hi => absurd hi (Nat.not_lt_zero _)⟩
                st := ⟨by omega,by decide,Or.inl ⟨rfl,rfl,rfl,rfl⟩⟩
                stk := stk
                mem := I.com.mem
                a := fun s c z' hz i hi => absurd hi (Nat.not_lt_zero _)
                zs := Nat.zero_le _
                hl := le_refl _
                hd := Nat.zero_le _ }
              hj := by decide
              hy := by omega
              yl := Or.inl ⟨rfl,rfl⟩
              he := Nat.zero_le _
              b := fun s c z' hz k hk => absurd hk (Nat.not_lt_zero _)
              vv := by simp [gs]
              vt := Nat.zero_le _
              wd := word0 Q (by omega)
              arr := A
              rt := by
                intro y' h1 h2
                rw [if_pos (show (0:UInt64).toNat = 0 from rfl)] at h2
                by_cases q : y' = y.toNat
                · rw [q]; exact done
                · exact rt y' h1 (by omega) }
        · rw [if_neg d0] at ok
          have d0' : d.toNat ≠ 0 := fun h => d0 (by rw [beq_iff_eq]; exact UInt64.toNat_inj.mp h)
          refine ih _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (Or.inl ⟨rfl,R,?_⟩) ok
          have lo : (if (e == 7) = true then low else mn low (look64 dp (w &&& 8191))).toNat ≤ low.toNat ∧
              (e.toNat < 7 → (if (e == 7) = true then low else mn low (look64 dp (w &&& 8191))).toNat ≤ (look dp (w &&& 8191).toNat).toNat) := by
            by_cases q : (e == 7) = true
            · rw [if_pos q]; refine ⟨le_refl _,fun h => ?_⟩
              rw [beq_iff_eq.mp q] at h; exact absurd h (by decide)
            · rw [if_neg q, mn_nat, look64_eq, UInt8.toNat_toUInt64]; exact ⟨Nat.min_le_left _ _,fun _ => Nat.min_le_right _ _⟩
          generalize (if (e == 7) = true then low else mn low (look64 dp (w &&& 8191))) = low' at *
          rw [j1]
          have yl := (I.yl.resolve_left (by omega)).2
          refine ⟨I.com.next (by omega) (le_refl _) lo.1 ?_,by omega,by omega,A 0,?_⟩
          · rw [← yl]
            exact row_done (I.b.mono (le_refl _) lo.1) (dead _ lo.2)
          · intro y' h1 h2
            rw [if_neg d0'] at h2
            exact I.rt y' h1 (by rw [if_neg d0']; exact h2)
      · rw [if_neg t0] at ok
        have ne : (e == 7) = false := by
          by_contra c
          rw [Bool.not_eq_false] at c
          rw [if_pos c] at t0; exact t0 rfl
        have e7 : e.toNat < 7 := by
          have c := beq_eq_false_iff_ne.mp ne
          have : e.toNat ≠ 7 := fun h => c (UInt64.toNat_inj.mp h)
          omega
        obtain ⟨w1,w2⟩ := word_step e7 I.wd
        rw [ne, if_neg (by simp), look64_eq, zero64, w1] at t0
        rw [ne] at ok
        simp only [Bool.false_eq_true, if_false, look64_eq, w1] at ok
        have eq0 : look s (at' F.blk (7*y.toNat+e.toNat)) = look s₀ (at' F.blk (7*y.toNat+e.toNat)) := by
          rcases I.arr.lk (at' F.blk (7*y.toNat+e.toNat)) with q | q
          · exact q
          · exact absurd (by rw [q.1]; rfl) t0
        have dn : d.toUInt8.toNat = d.toNat := by
          rw [UInt64.toNat_toUInt8]; exact Nat.mod_eq_of_lt (by omega)
        have A := I.arr.take (by omega) (by intro q; exact t0 (by rw [q]; rfl)) dn
        have hg := gs_snoc (F := F) (s₀ := s₀) (base := (base.toNat:Int)) e.toNat (7*y.toNat)
        have iv := I.vv
        generalize hc : at' F.blk (7*y.toNat+e.toNat) = c at *
        have tl := UInt8.toNat_lt (look s c)
        have ad := add64 (t := look s c) hb (v := v) (by omega)
        have vv : ((v + base + 4 * (look s c).toUInt64).toNat : Int) = z.toNat + gs F s₀ base.toNat (e.toNat+1) (7*y.toNat) := by
          rw [ad, hg, ← eq0]; unfold gain; push_cast; rw [iv]; ring
        generalize v + base + 4 * (look s c).toUInt64 = u at *
        have e1 : (e+1).toNat = e.toNat+1 := by simp only [UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_div, UInt64.toNat_mod, UInt64.reduceToNat, UInt64.toNat_sub]; omega
        generalize put s c 0 = s1 at *
        generalize put dp c d.toUInt8 = dp1 at *
        generalize (if (e == 3) = true then at64 S.recs (4*y.toNat+1) else w >>> 13) = w' at *
        by_cases lw : u ≤ kap
        · rw [if_pos lw] at ok
          have lw' := UInt64.le_iff_toNat_le.mp lw
          have sn : (mn sl (kap-u)).toNat = min sl.toNat (kap.toNat-u.toNat) := by
            rw [mn_nat, UInt64.toNat_sub_of_le _ _ lw]
          refine ih _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (Or.inr ⟨R,?_⟩) ok
          rw [e1, sn]
          exact I.more e7 (by omega) (le_refl _) (by omega) vv
            ((I.b.mono (by omega) (le_refl _)).low (by rw [← vv]; omega)) w2 A
        · rw [if_neg lw] at ok
          have lw' : ¬ u.toNat ≤ kap.toNat := fun h => lw (UInt64.le_iff_toNat_le.mpr h)
          by_cases hi : top < u
          · rw [if_pos hi] at ok; simp [bad] at ok
          · rw [if_neg hi] at ok
            have hi' : ¬ top.toNat < u.toNat := fun h => hi (UInt64.lt_iff_toNat_lt.mpr h)
            have sub : (u - kap).toNat = u.toNat - kap.toNat := UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega))
            have d1 : (d+1).toNat = d.toNat+1 := by simp only [UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_div, UInt64.toNat_mod, UInt64.reduceToNat, UInt64.toNat_sub]; omega
            have ls := Q.lst _ hy _ e7
            have xlt := Q.lt _ hy _ e7
            rw [u64_nat, u64_nat] at ls
            rw [← ls] at xlt
            have pl := place_ok (x := lastQ S y e) (h := push h j e) (by omega)
            -- a stored result is used
            have use : ∀ a : UInt64, covers a (u-kap) (push h j e) (d+1) = true →
                (Lem F n s₀ base.toNat kap.toNat ((top.toNat:Int)-kap.toNat) (at' F.lst (7*y.toNat+e.toNat)) (wordZ a).toNat (wordM a).toNat
                  (a.toNat % 281474976710656) ∧ ((wordZ a).toNat:Int) ≤ (top.toNat:Int)-kap.toNat) →
                Inv0 F S n s₀ base.toNat kap.toNat top.toNat R d.toNat x.toNat z.toNat h.toNat j.toNat (mn sl (wordZ a - (u-kap))).toNat
                  (mn low (d+1 - wordM a)).toNat y.toNat (e+1).toNat u.toNat w' st.toList.reverse tb dp1 s1 := by
              intro a c ⟨L,L2⟩
              obtain ⟨c1,c2,c3,c4,_⟩ := covers_ok c
              have m1 : (wordZ a - (u-kap)).toNat = (wordZ a).toNat - (u-kap).toNat := UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr c1)
              have m2 : (d+1 - wordM a).toNat = d.toNat+1 - (wordM a).toNat := by
                rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr c2), d1]
              rw [mn_nat, mn_nat, m1, m2, e1]
              exact I.more e7 (Nat.min_le_left _ _) (Nat.min_le_left _ _) (by omega) vv
                (I.hit e7 d1 c (by omega) vv L (Nat.min_le_left _ _) (by omega) (by omega) kt (Nat.min_le_left _ _) (Nat.min_le_right _ _)) w2 A
            have mem : ∀ i, 32*(lastQ S y e).toNat ≤ i → i < 32*(lastQ S y e).toNat+32 → covers (at64 tb i) (u-kap) (push h j e) (d+1) = true → _ :=
              fun i i1 i2 c => I.com.mem _ xlt i i1 i2 (by have := (covers_ok c).1; omega)
            rw [ls] at mem
            rw [ls] at pl
            by_cases ca : covers (at64 tb (place (lastQ S y e) (push h j e)).toNat) (u-kap) (push h j e) (d+1) = true
            · rw [if_pos ca] at ok
              exact ih _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (Or.inr ⟨R,use _ ca (mem _ pl.1 (by omega) ca)⟩) ok
            · rw [if_neg ca] at ok
              by_cases cb : covers (at64 tb ((place (lastQ S y e) (push h j e)).toNat+1)) (u-kap) (push h j e) (d+1) = true
              · rw [if_pos cb] at ok
                exact ih _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (Or.inr ⟨R,use _ cb (mem _ (by omega) pl.2 cb)⟩) ok
              · rw [if_neg cb] at ok
                by_cases dd : 250 ≤ d
                · rw [if_pos dd] at ok; simp [bad] at ok
                · rw [if_neg dd] at ok
                  have dd' : ¬ 250 ≤ d.toNat := fun h => dd (UInt64.le_iff_toNat_le.mpr h)
                  refine ih _ _ _ _ _ _ _ _ _ _ _ _ _ _ w (Or.inl ⟨rfl,ext' R d.toNat y.toNat j.toNat e.toNat,?_⟩) ok
                  have tu : (top-u).toNat = top.toNat-u.toNat := UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega))
                  have sr : ((st.push (frB x u z sl low)).push (frA h j e)).toList.reverse = frA h j e :: frB x u z sl low :: st.toList.reverse := by simp
                  rw [sr, d1, ls, tu]
                  exact I.deeper Q e7 (by omega) (v' := u) (by omega) (by omega) vv (by omega) A
end Priced
