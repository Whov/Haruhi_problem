import PFlat2

/-! The loop with a memory is right. -/
set_option linter.all false
set_option linter.deprecated false
namespace Priced
open CoverToChains SuperpermLowerBounds Hunter PreimageChain IntervalBound

variable {F : Net} {S : Quick} {n : Nat} {s₀ : ByteArray} {base kap top : Nat}

theorem word0 (Q : QFacts F S n) {y : Nat} (hy : y < n) :
    blocks64 (at64 S.recs (4*y+1)) (7-0) (at64 S.recs (4*y)) = tab F (7*y+0) (7-0) := by
  have w := Q.word _ hy 0 (by omega)
  have : wordQ S y.toUInt64 (0:Nat).toUInt64 = at64 S.recs (4*y) := by
    have e : y.toUInt64.toNat = y := Nat.mod_eq_of_lt (by have := Q.small; omega)
    unfold wordQ; rw [show ((0:Nat).toUInt64) = 0 by rfl, if_pos (by decide), show (13*0:UInt64) = 0 by decide, UInt64.shiftRight_zero, e]
  rw [this] at w
  exact w

/-- Enter a row after the state. -/
theorem Inv8.enter (Q : QFacts F S n) {R : Nat → Rw} {d x z h j sl low : Nat} {l : List Nat} {tb : Array Nat} {dp s : ByteArray}
    (I : Inv8 F n s₀ base kap top R d x z h j sl low l tb dp s) (hj : j < 5) (kt : kap ≤ top) {y : Nat} (hy : y = at' F.suc (5*x+j)) :
    Inv0 F S n s₀ base kap top R d x z h j sl low y 0 z (at64 S.recs (4*y)) l tb dp s where
  com := I.com
  hj := hj
  hy := hy ▸ Q.suc _ I.com.st.hx _ hj
  yl := Or.inr ⟨I.d1,hy⟩
  he := by omega
  b := fun s c z' hz k hk => absurd hk (Nat.not_lt_zero _)
  vv := by simp [gs]
  vt := by have := I.com.zs; omega
  wd := word0 Q (hy ▸ Q.suc _ I.com.st.hx _ hj)
  arr := I.arr.undo (y := 0) (e := 0) I.arr.ss fun c => Or.inr ⟨rfl,fun i hi => absurd hi (Nat.not_lt_zero _)⟩
  rt := by intro y' h1 h2; rw [if_neg (by have := I.d1; omega)] at h2; exact I.rt y' h1 (by rw [if_neg (by have := I.d1; omega)]; exact h2)

/-- A state is finished: what it says about its last vertex. -/
theorem Inv8.good {R : Nat → Rw} {d x z h j sl low : Nat} {l : List Nat} {tb : Array Nat} {dp s : ByteArray}
    (I : Inv8 F n s₀ base kap top R d x z h j sl low l tb dp s) (hj : ¬ j < 5) :
    ∀ s, Cls F s₀ R low d s → ∀ z' : Int, z' ≤ (z:Int)+sl → Good F base kap ((top:Int)-kap) x z' s :=
  fun s c z' hz => good_of_rows fun i hi => I.com.a s c z' hz i (by omega) hi

/-- Back to the row before. -/
theorem Inv8.leave (Q : QFacts F S n) {R : Nat → Rw} {d x z h j sl low : Nat} {l : List Nat} {tb tb' : Array Nat} {dp s : ByteArray}
    (I : Inv8 F n s₀ base kap top R d x z h j sl low l tb dp s) (hj : ¬ j < 5) (kt : kap ≤ top)
    (M : Mem F n s₀ base kap ((top:Int)-kap) tb') :
    ∃ (x' v z' sl' low' h' j' e : UInt64) (y : Nat) (t : List Nat), l = frA h' j' e :: frB x' v z' sl' low' :: t ∧
      x'.toNat < n ∧ v.toNat ≤ top ∧ z'.toNat + sl'.toNat ≤ top - kap ∧ low'.toNat ≤ 250 ∧ h'.toNat < 281474976710656 ∧
      j'.toNat < 5 ∧ e.toNat < 7 ∧ (d - 1 = 0 → y = x'.toNat) ∧ (1 ≤ d - 1 → y = at' F.suc (5*x'.toNat+j'.toNat)) ∧
      ∀ w, blocks64 (at64 S.recs (4*y+1)) (7-(e.toNat+1)) w = tab F (7*y+(e.toNat+1)) (7-(e.toNat+1)) →
      Inv0 F S n s₀ base kap top R (d-1) x'.toNat z'.toNat h'.toNat j'.toNat (min sl sl'.toNat) (min low low'.toNat) y (e.toNat+1) v.toNat
        w t tb' dp s := by
  obtain ⟨d,rfl⟩ : ∃ k, d = k+1 := ⟨d-1,by have := I.d1; omega⟩
  obtain ⟨x',v,z',sl',low',h',j',e,y,t,a,f,g,q⟩ := I.com.stk
  have hd := I.com.hd
  have rw' := f.row
  have G := I.good hj
  have zs := I.com.zs
  have hl := I.com.hl
  have fz := f.zs
  have fl := f.hl
  have xe : at' F.lst (7*y+e.toNat) = x := by
    have p := (I.com.st.c.resolve_left (by omega)).2.1.x
    rw [Nat.add_sub_cancel] at p
    unfold Rw.last at p
    rw [rw'] at p; exact p
  refine ⟨x',v,z',sl',low',h',j',e,y,t,a,f.st.hx,f.vt,f.zs,by omega,f.st.hh,f.hj,f.he,?_,?_,?_⟩
  · intro h; exact (f.yl.resolve_right (by omega)).2
  · intro h; exact (f.yl.resolve_left (by omega)).2
  intro w wd
  rw [Nat.add_sub_cancel]
  exact {
    com := {
      rows := ⟨fun i hi => I.com.rows.rg i (by omega),fun i hi => I.com.rows.link i (by omega)⟩
      st := f.st
      stk := q
      mem := M
      a := f.a.mono (by omega) (by omega)
      zs := by omega
      hl := by omega
      hd := by omega }
    hj := f.hj
    hy := f.hy
    yl := f.yl
    he := f.he
    b := by
      refine (f.b.mono (sl' := ((min sl sl'.toNat : Nat):Int)) (l' := min low low'.toNat) (by omega) (by omega)).child (lc := low) (zc := z) (sc := sl)
        ⟨by rw [rw'],by rw [rw']⟩ ?_ (by omega) (by omega) (by omega) ?_
      · rw [← f.vv]; push_cast [g]; ring
      · rw [xe]; exact G
    vv := f.vv
    vt := f.vt
    wd := wd
    arr := (ArrI.shift (by rw [rw']) (by rw [rw'])).mpr I.arr
    rt := by
      intro y' h1 h2
      refine I.rt y' h1 ?_
      rw [if_neg (by omega)]
      by_cases c : d = 0
      · subst c; rw [rw']; simpa using h2
      · rwa [if_neg c] at h2 }

/-- One more block taken, all ends up to it done. -/
theorem Inv0.more {R : Nat → Rw} {d x z h j sl low y e v : Nat} {w : UInt64} {l : List Nat} {tb : Array Nat} {dp s : ByteArray}
    (I : Inv0 F S n s₀ base kap top R d x z h j sl low y e v w l tb dp s) (he : e < 7) {sl' low' v' : Nat} {w' : UInt64} {s' dp' : ByteArray}
    (a : sl' ≤ sl) (b : low' ≤ low) (hv : v' ≤ top) (vv : (v':Int) = z + gs F s₀ base (e+1) (7*y))
    (B : ClB F s₀ base kap ((top:Int)-kap) R d z sl' low' y (e+1))
    (wd : blocks64 (at64 S.recs (4*y+1)) (7-(e+1)) w' = tab F (7*y+(e+1)) (7-(e+1))) (A : ArrI F s₀ R d y (e+1) s' dp') :
    Inv0 F S n s₀ base kap top R d x z h j sl' low' y (e+1) v' w' l tb dp' s' where
  com := { I.com with
    a := I.com.a.mono (by omega) b
    zs := by have := I.com.zs; omega
    hl := b.trans I.com.hl }
  hj := I.hj
  hy := I.hy
  yl := I.yl
  he := he
  b := B
  vv := vv
  vt := hv
  wd := wd
  arr := A
  rt := I.rt

/-- The path with the present row. -/
def ext' (R : Nat → Rw) (d y j e : Nat) : Nat → Rw := fun i => if i = d then ⟨y,j,e⟩ else R i

theorem ext_lt {R : Nat → Rw} {d y j e : Nat} : ∀ i < d, R i = ext' R d y j e i := fun i hi => by
  unfold ext'; rw [if_neg (by omega)]
theorem ext_at {R : Nat → Rw} {d y j e : Nat} : ext' R d y j e d = ⟨y,j,e⟩ := by unfold ext'; rw [if_pos rfl]

/-- The path up to the state after `e+1` blocks. -/
theorem Inv0.path {R : Nat → Rw} {d x z sl low y v : Nat} {w h j e : UInt64} {l : List Nat} {tb : Array Nat} {dp s : ByteArray}
    (I : Inv0 F S n s₀ base kap top R d x z h.toNat j.toNat sl low y e.toNat v w l tb dp s) (he : e.toNat < 7) :
    Rows F n (ext' R d y j.toNat e.toNat) (d+1) ∧
    Past F (ext' R d y j.toNat e.toNat) (d+1) (at' F.lst (7*y+e.toNat)) (push h j e).toNat ∧
    (d+1 = 1 → (push h j e).toNat / 64 % 8 = 7 ∧ (push h j e).toNat / 8 % 8 = 0) := by
  have hj := I.hj
  have row := I.com.rows
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,?_⟩
  · intro i hi
    by_cases q : i = d
    · subst q; rw [ext_at]; exact ⟨I.hy,hj,he⟩
    · rw [← ext_lt i (by omega)]; exact row.rg i (by omega)
  · intro i hi
    by_cases q : i+1 = d
    · rw [q, ← ext_lt i (by omega), ext_at]
      obtain ⟨a,b⟩ := I.yl.resolve_left (by omega)
      have := (I.com.st.c.resolve_left (by omega)).2.1.x
      rw [← q, Nat.add_sub_cancel] at this
      rw [this]; exact b
    · rw [← ext_lt i (by omega), ← ext_lt (i+1) (by omega)]; exact row.link i (by omega)
  · rw [Nat.add_sub_cancel, ext_at]
  · intro k h8 hk
    cases k with
    | zero => rw [push_dig0 hj he, Nat.add_sub_cancel, Nat.sub_zero, ext_at]
    | succ k =>
      rw [push_dig hj he h8, show d+1-1-(k+1) = d-1-k by omega, ← ext_lt _ (by omega)]
      exact (I.com.st.c.resolve_left (by omega)).2.1.dig k (by omega) (by omega)
  · intro d0
    obtain ⟨_,_,j0,h7⟩ := I.com.st.c.resolve_right (by omega)
    rw [push_nat hj he, h7, j0]; omega

/-- Enter the state after a row. -/
theorem Inv0.deeper (Q : QFacts F S n) {R : Nat → Rw} {d y : Nat} {x z h j sl low e v w : UInt64} {l : List Nat} {tb : Array Nat} {dp dp' s s' : ByteArray}
    (I : Inv0 F S n s₀ base kap top R d x.toNat z.toNat h.toNat j.toNat sl.toNat low.toNat y e.toNat v.toNat w l tb dp s) (he : e.toNat < 7)
    (hd : d < 250) {v' : UInt64} {zc sc : Nat} (hz : v'.toNat = zc + kap) (hv : v'.toNat ≤ top) (vv : (v'.toNat:Int) = z.toNat + gs F s₀ base (e.toNat+1) (7*y))
    (hs : zc + sc ≤ top - kap) (A : ArrI F s₀ R d y (e.toNat+1) s' dp') :
    Inv8 F n s₀ base kap top (ext' R d y j.toNat e.toNat) (d+1) (at' F.lst (7*y+e.toNat)) zc (push h j e).toNat 0 sc (d+1)
      (frA h j e :: frB x v' z sl low :: l) tb dp' s' where
  com := {
    rows := (I.path he).1
    st := ⟨Q.lt _ I.hy _ he,push_lt I.hj he,Or.inr ⟨by omega,(I.path he).2⟩⟩
    stk := ⟨x,v',z,sl,low,h,j,e,y,l,rfl,{
        row := ext_at
        hy := I.hy
        hj := I.hj
        he := he
        st := I.com.st.congr ext_lt
        yl := I.yl
        a := I.com.a.congr ext_lt
        b := I.b.congr ext_lt
        vv := vv
        vt := hv
        zs := I.com.zs
        hl := I.com.hl },hz,Stk.congr d _ _ ext_lt I.com.stk⟩
    mem := I.com.mem
    a := fun s c z' hz i hi => absurd hi (Nat.not_lt_zero _)
    zs := hs
    hl := le_refl _
    hd := by omega }
  d1 := by omega
  hj := by omega
  arr := (ArrI.shift (by rw [ext_at]) (by rw [ext_at])).mp (A.congr ext_lt)
  rt := by
    intro y' h1 h2
    refine I.rt y' h1 ?_
    rw [if_neg (by omega)] at h2
    by_cases c : d = 0
    · subst c; rw [ext_at] at h2; simpa using h2
    · rw [if_neg c, ext_lt (R := R) (d := d) (j := j.toNat) (e := e.toNat) (y := y) 0 (by omega)]; exact h2

/-- A stored result closes the state after `e+1` blocks. -/
theorem Inv0.hit {R : Nat → Rw} {d x z sl low y v : Nat} {w h j e a : UInt64} {l : List Nat} {tb : Array Nat} {dp s : ByteArray}
    (I : Inv0 F S n s₀ base kap top R d x z h.toNat j.toNat sl low y e.toNat v w l tb dp s) (he : e.toNat < 7)
    {zc : UInt64} {v' sl' low' : Nat} {dd : UInt64} (hdd : dd.toNat = d+1)
    (hc : covers a zc (push h j e) dd = true) (hz : v' = zc.toNat + kap) (vv : (v':Int) = z + gs F s₀ base (e.toNat+1) (7*y))
    (L : Lem F n s₀ base kap ((top:Int)-kap) (at' F.lst (7*y+e.toNat)) (wordZ a).toNat (wordM a).toNat (a.toNat % 281474976710656))
    (h1 : sl' ≤ sl) (h2 : sl' + zc.toNat ≤ (wordZ a).toNat) (h3 : zc.toNat + sl' ≤ top - kap) (kt : kap ≤ top)
    (l1 : low' ≤ low) (l2 : low' ≤ d+1-(wordM a).toNat) :
    ClB F s₀ base kap ((top:Int)-kap) R d z sl' low' y (e.toNat+1) := by
  obtain ⟨c1,c2,c3,c4,c5⟩ := covers_ok hc
  obtain ⟨p1,p2,p3⟩ := I.path he
  rw [hdd] at c2
  have g := hit_ok p1 p2 c3 c4 c2 c5 L
  have b := (I.b.mono (sl' := (sl':Int)) (l' := low') (by omega) l1).congr (ext_lt (y := y) (j := j.toNat) (e := e.toNat))
  refine ClB.congr (R := ext' R d y j.toNat e.toNat) (fun i hi => (ext_lt i hi).symm) ?_
  refine b.child (lc := d+1-(wordM a).toNat) (zc := zc.toNat) (sc := sl') ⟨by rw [ext_at],by rw [ext_at]⟩ ?_ (le_refl _) l2 (by omega) ?_
  · rw [← vv, hz]; push_cast; ring
  · intro s c z' hz'
    exact g s c z' (by omega)
end Priced
