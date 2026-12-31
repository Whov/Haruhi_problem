import PFlatB

/-! The invariant of the loop with a memory. -/
set_option linter.all false
set_option linter.deprecated false
namespace Priced
open CoverToChains SuperpermLowerBounds Hunter PreimageChain IntervalBound

section
variable (F : Net) (S : Quick) (n : Nat) (s₀ : ByteArray) (base kap top : Nat)

def RB (r : Rw) (c : Nat) : Prop := ∃ k ≤ r.e, at' F.blk (7*r.y+k) = c
def Cur (y e c : Nat) : Prop := ∃ k < e, at' F.blk (7*y+k) = c

structure ArrI (R : Nat → Rw) (d y e : Nat) (s dp : ByteArray) : Prop where
  ss : s.size = s₀.size
  ds : dp.size = s₀.size
  lk : ∀ c, look s c = look s₀ c ∨ (look s c = 0 ∧ ((∃ i < d, RB F (R i) c) ∨ Cur F y e c))
  u1 : ∀ i < d, ∀ c, RB F (R i) c → look s c = 0 ∧ look s₀ c ≠ 0 ∧ (look dp c).toNat = i
  u2 : ∀ c, Cur F y e c → look s c = 0 ∧ look s₀ c ≠ 0 ∧ (look dp c).toNat = d

/-- The state itself. -/
structure St (R : Nat → Rw) (d x z h j : Nat) : Prop where
  hx : x < n
  hh : h < 281474976710656
  c : (d = 0 ∧ z = 0 ∧ j = 0 ∧ h = 7) ∨ (1 ≤ d ∧ Past F R d x h ∧ (d = 1 → h / 64 % 8 = 7 ∧ h / 8 % 8 = 0))

def Yl (d x j y : Nat) : Prop := (d = 0 ∧ y = x) ∨ (1 ≤ d ∧ y = at' F.suc (5*x+j))

structure Fr (R : Nat → Rw) (d x v z sl low h j e y : Nat) : Prop where
  row : R d = ⟨y,j,e⟩
  hy : y < n
  hj : j < 5
  he : e < 7
  st : St F n R d x z h j
  yl : Yl F d x j y
  a : ClA F s₀ base kap ((top:Int)-kap) R d x z sl low j
  b : ClB F s₀ base kap ((top:Int)-kap) R d z sl low y e
  vv : (v:Int) = z + gs F s₀ base (e+1) (7*y)
  vt : v ≤ top
  zs : z + sl ≤ top - kap
  hl : low ≤ d

def Stk (R : Nat → Rw) : Nat → Nat → List Nat → Prop
  | 0,_,l => l = []
  | d+1,zc,l => ∃ (x v z sl low h j e : UInt64) (y : Nat) (t : List Nat), l = frA h j e :: frB x v z sl low :: t ∧
      Fr F n s₀ base kap top R d x.toNat v.toNat z.toNat sl.toNat low.toNat h.toNat j.toNat e.toNat y ∧
      v.toNat = zc + kap ∧ Stk R d z.toNat t

/-- First rows after the present one are done. -/
def Rt (R : Nat → Rw) (d y : Nat) : Prop :=
  ∀ y' < n, (if d = 0 then y else (R 0).y) < y' → Row0 F base kap ((top:Int)-kap) y' 0 s₀

structure Com (R : Nat → Rw) (d x z h j sl low : Nat) (l : List Nat) (tb : Array Nat) : Prop where
  rows : Rows F n R d
  st : St F n R d x z h j
  stk : Stk F n s₀ base kap top R d z l
  mem : Mem F n s₀ base kap ((top:Int)-kap) tb
  a : ClA F s₀ base kap ((top:Int)-kap) R d x z sl low j
  zs : z + sl ≤ top - kap
  hl : low ≤ d
  hd : d ≤ 250

structure Inv8 (R : Nat → Rw) (d x z h j sl low : Nat) (l : List Nat) (tb : Array Nat) (dp s : ByteArray) : Prop where
  com : Com F n s₀ base kap top R d x z h j sl low l tb
  d1 : 1 ≤ d
  hj : j ≤ 5
  arr : ArrI F s₀ R d 0 0 s dp
  rt : Rt F n s₀ base kap top R d 0

structure Inv0 (R : Nat → Rw) (d x z h j sl low y e v : Nat) (w : UInt64) (l : List Nat) (tb : Array Nat) (dp s : ByteArray) : Prop where
  com : Com F n s₀ base kap top R d x z h j sl low l tb
  hj : j < 5
  hy : y < n
  yl : Yl F d x j y
  he : e ≤ 7
  b : ClB F s₀ base kap ((top:Int)-kap) R d z sl low y e
  vv : (v:Int) = z + gs F s₀ base e (7*y)
  vt : v ≤ top
  wd : blocks64 (at64 S.recs (4*y+1)) (7-e) w = tab F (7*y+e) (7-e)
  arr : ArrI F s₀ R d y e s dp
  rt : Rt F n s₀ base kap top R d y
end

variable {F : Net} {S : Quick} {n : Nat} {s₀ : ByteArray} {base kap top : Nat}

theorem Past.congr {R R' : Nat → Rw} {d x h : Nat} (e : ∀ i < d, R i = R' i) (h1 : 1 ≤ d) (p : Past F R d x h) : Past F R' d x h :=
  ⟨by rw [← e _ (by omega)]; exact p.x,fun k a b => by rw [← e _ (by omega)]; exact p.dig k a b⟩

theorem St.congr {R R' : Nat → Rw} {d x z h j : Nat} (e : ∀ i < d, R i = R' i) (p : St F n R d x z h j) : St F n R' d x z h j :=
  ⟨p.hx,p.hh,p.c.imp id fun ⟨a,b,c⟩ => ⟨a,b.congr e a,c⟩⟩

theorem Fr.congr {R R' : Nat → Rw} {d x v z sl low h j e y : Nat} (q : ∀ i < d+1, R i = R' i)
    (p : Fr F n s₀ base kap top R d x v z sl low h j e y) : Fr F n s₀ base kap top R' d x v z sl low h j e y where
  row := by rw [← q d (by omega)]; exact p.row
  hy := p.hy
  hj := p.hj
  he := p.he
  st := p.st.congr fun i hi => q i (by omega)
  yl := p.yl
  a := p.a.congr fun i hi => q i (by omega)
  b := p.b.congr fun i hi => q i (by omega)
  vv := p.vv
  vt := p.vt
  zs := p.zs
  hl := p.hl

theorem Stk.congr {R R' : Nat → Rw} (d : Nat) : ∀ (zc : Nat) (l : List Nat), (∀ i < d, R i = R' i) →
    Stk F n s₀ base kap top R d zc l → Stk F n s₀ base kap top R' d zc l := by
  induction d with
  | zero => intro zc l _ h; exact h
  | succ d ih =>
    rintro zc l e ⟨x,v,z,sl,low,h,j,k,y,t,a,b,c,q⟩
    exact ⟨x,v,z,sl,low,h,j,k,y,t,a,b.congr e,c,ih _ _ (fun i hi => e i (by omega)) q⟩

theorem RB.used {r : Rw} {s : ByteArray} (h : RUsed F r s) {c : Nat} (q : RB F r c) : look s c = 0 := by
  obtain ⟨k,hk,rfl⟩ := q; exact h k hk

/-- One row after the state is done. -/
theorem Com.next {R : Nat → Rw} {d x z h j sl low sl' low' : Nat} {l : List Nat} {tb : Array Nat}
    (C : Com F n s₀ base kap top R d x z h j sl low l tb) (d1 : 1 ≤ d) (a : sl' ≤ sl) (b : low' ≤ low)
    (r : ∀ s, Cls F s₀ R low' d s → ∀ z' : Int, z' ≤ (z:Int)+sl' → Row0 F base kap ((top:Int)-kap) (at' F.suc (5*x+j)) z' s) :
    Com F n s₀ base kap top R d x z h (j+1) sl' low' l tb where
  rows := C.rows
  st := ⟨C.st.hx,C.st.hh,Or.inr (C.st.c.resolve_left (by omega))⟩
  stk := C.stk
  mem := C.mem
  a := (C.a.mono (by omega) b).next r
  zs := by have := C.zs; omega
  hl := b.trans C.hl
  hd := C.hd

/-- A block that cannot be taken lies in a row from `low` on, or was never free. -/
theorem ArrI.dead {R : Nat → Rw} {d y e low : Nat} {s dp : ByteArray} (A : ArrI F s₀ R d y e s dp) (hy : y < n)
    (dis : ∀ y < n, ∀ e < 7, ∀ i < e, at' F.blk (7*y+i) ≠ at' F.blk (7*y+e)) (he : e < 7)
    (z : look s (at' F.blk (7*y+e)) = 0) (hl : low ≤ (look dp (at' F.blk (7*y+e))).toNat) :
    ∀ s', Cls F s₀ R low d s' → look s' (at' F.blk (7*y+e)) = 0 := by
  intro s' c
  rcases A.lk (at' F.blk (7*y+e)) with q | ⟨_,⟨i,hi,q⟩|⟨k,hk,q⟩⟩
  · rcases c.1 (at' F.blk (7*y+e)) with r | r
    · rw [r, ← q, z]
    · exact r
  · have := (A.u1 i hi _ q).2.2
    exact RB.used (c.2 i (by omega) hi) q
  · exact absurd q (dis y hy e he k hk)

theorem ArrI.take {R : Nat → Rw} {d y e : Nat} {s dp : ByteArray} (A : ArrI F s₀ R d y e s dp) (hd : d < 256)
    (z : look s (at' F.blk (7*y+e)) ≠ 0) {t : UInt8} (ht : t.toNat = d) :
    ArrI F s₀ R d y (e+1) (put s (at' F.blk (7*y+e)) 0) (put dp (at' F.blk (7*y+e)) t) := by
  have out : ∀ c, at' F.blk (7*y+e) = c → look s c ≠ 0 := fun c h => h ▸ z
  have eq : look s (at' F.blk (7*y+e)) = look s₀ (at' F.blk (7*y+e)) := by
    rcases A.lk (at' F.blk (7*y+e)) with q | q
    · exact q
    · exact absurd q.1 z
  refine ⟨by rw [size_put]; exact A.ss,by rw [size_put]; exact A.ds,?_,?_,?_⟩
  · intro c
    by_cases q : at' F.blk (7*y+e) = c
    · subst q; exact Or.inr ⟨look_put_zero _ _,Or.inr ⟨e,by omega,rfl⟩⟩
    · rw [look_put_ne q]
      rcases A.lk c with r | ⟨a,b|⟨k,hk,b⟩⟩
      · exact Or.inl r
      · exact Or.inr ⟨a,Or.inl b⟩
      · exact Or.inr ⟨a,Or.inr ⟨k,by omega,b⟩⟩
  · intro i hi c hc
    have u := A.u1 i hi c hc
    have q : at' F.blk (7*y+e) ≠ c := fun q => out c q u.1
    rw [look_put_ne q, look_put_ne q]; exact u
  · rintro c ⟨k,hk,hc⟩
    by_cases q : at' F.blk (7*y+e) = c
    · subst q
      refine ⟨look_put_zero _ _,eq ▸ z,?_⟩
      rw [look_put_same (by rw [A.ds, ← A.ss]; exact lt_of_look z)]; exact ht
    · rw [look_put_ne q, look_put_ne q]
      exact A.u2 c ⟨k,by by_contra r; exact q (by rw [← hc]; congr 2; omega),hc⟩

theorem ArrI.undo {R : Nat → Rw} {d y e y' : Nat} {s s' dp : ByteArray} (A : ArrI F s₀ R d y e s dp) (hs : s'.size = s₀.size)
    (b : ∀ c, (look s' c = look s₀ c ∧ Cur F y e c) ∨ (look s' c = look s c ∧ ∀ i < e, at' F.blk (7*y+i) ≠ c)) :
    ArrI F s₀ R d y' 0 s' dp := by
  refine ⟨hs,A.ds,?_,?_,fun c ⟨k,hk,_⟩ => absurd hk (Nat.not_lt_zero _)⟩
  · intro c
    rcases b c with ⟨p,_⟩ | ⟨p,q⟩
    · exact Or.inl p
    · rw [p]
      rcases A.lk c with r | ⟨a,b|⟨k,hk,b⟩⟩
      · exact Or.inl r
      · exact Or.inr ⟨a,Or.inl b⟩
      · exact absurd b (q k hk)
  · intro i hi c hc
    have u := A.u1 i hi c hc
    rcases b c with ⟨p,q⟩ | ⟨p,q⟩
    · have := (A.u2 c q).2.2; omega
    · rw [p]; exact u

theorem ArrI.shift {R : Nat → Rw} {d y e y' : Nat} {s dp : ByteArray} (hy : (R d).y = y) (he : (R d).e = e) :
    ArrI F s₀ R d y (e+1) s dp ↔ ArrI F s₀ R (d+1) y' 0 s dp := by
  have cr : ∀ c, Cur F y (e+1) c ↔ RB F (R d) c := by
    intro c
    unfold Cur RB
    rw [hy, he]
    exact ⟨fun ⟨k,a,b⟩ => ⟨k,by omega,b⟩,fun ⟨k,a,b⟩ => ⟨k,by omega,b⟩⟩
  constructor
  · intro A
    refine ⟨A.ss,A.ds,?_,?_,fun c ⟨k,hk,_⟩ => absurd hk (Nat.not_lt_zero _)⟩
    · intro c
      rcases A.lk c with r | ⟨a,⟨i,hi,b⟩|b⟩
      · exact Or.inl r
      · exact Or.inr ⟨a,Or.inl ⟨i,by omega,b⟩⟩
      · exact Or.inr ⟨a,Or.inl ⟨d,by omega,(cr c).mp b⟩⟩
    · intro i hi c hc
      by_cases q : i = d
      · subst q; exact A.u2 c ((cr c).mpr hc)
      · exact A.u1 i (by omega) c hc
  · intro A
    refine ⟨A.ss,A.ds,?_,fun i hi c hc => A.u1 i (by omega) c hc,fun c hc => A.u1 d (by omega) c ((cr c).mp hc)⟩
    intro c
    rcases A.lk c with r | ⟨a,⟨i,hi,b⟩|⟨k,hk,b⟩⟩
    · exact Or.inl r
    · by_cases q : i = d
      · subst q; exact Or.inr ⟨a,Or.inr ((cr c).mpr b)⟩
      · exact Or.inr ⟨a,Or.inl ⟨i,by omega,b⟩⟩
    · exact absurd hk (Nat.not_lt_zero _)

theorem ArrI.congr {R R' : Nat → Rw} {d y e : Nat} {s dp : ByteArray} (q : ∀ i < d, R i = R' i) (A : ArrI F s₀ R d y e s dp) :
    ArrI F s₀ R' d y e s dp := by
  refine ⟨A.ss,A.ds,?_,fun i hi c hc => A.u1 i hi c (by rw [q i hi]; exact hc),A.u2⟩
  intro c
  rcases A.lk c with r | ⟨a,⟨i,hi,b⟩|b⟩
  · exact Or.inl r
  · exact Or.inr ⟨a,Or.inl ⟨i,hi,by rw [← q i hi]; exact b⟩⟩
  · exact Or.inr ⟨a,Or.inr b⟩

/-- Rows left out by the table. -/
theorem skip_ok {R : Nat → Rw} {d low c z y sl : Nat} (hy : y < n) (hc : c < 8)
    (h : z/16 < (byte (needOf F base kap n s₀) (8*y+c)).toNat)
    (hs : z + sl ≤ 16*(byte (needOf F base kap n s₀) (8*y+c)).toNat - 1)
    (cp : c = 7 ∨ ∀ s, Cls F s₀ R low d s → look s (at' F.blk (7*y+c)) = 0) :
    ∀ s, Cls F s₀ R low d s → ∀ z' : Int, z' ≤ (z:Int)+sl → Row0 F base kap ((top:Int)-kap) y z' s := by
  rw [need_eq hy hc] at h hs
  intro s cl z' hz m k hk A' s' t p
  exfalso
  change taken F base (k+1) (7*y) (z'-kap) s = _ at t
  by_cases kc : k < c
  · obtain ⟨a,_⟩ := taken_facts cl.1 t
    have t2 : ∃ s2, taken F base (k+1) (7*y) (((z+sl : Nat):Int)-kap) s = some (((z+sl : Nat):Int)-kap + gs F s₀ base (k+1) (7*y), s2) := by
      have gen : ∀ (k p : Nat) (A B : Int) (s : ByteArray) (r : Int × ByteArray), taken F base k p A s = some r →
          ∃ q, taken F base k p B s = some q := by
        intro k
        induction k with
        | zero => intro p A B s r _; exact ⟨_,rfl⟩
        | succ k ih =>
          intro p A B s r h
          rw [taken] at h ⊢; try dsimp only at h ⊢
          split at h
          · exact absurd h (by simp)
          · next q => rw [if_neg q]; exact ih _ _ _ _ _ h
      obtain ⟨⟨q1,q2⟩,q⟩ := gen _ _ _ (((z+sl : Nat):Int)-kap) _ _ t
      have := (taken_facts cl.1 q).1
      exact ⟨q2,by rw [q, this]⟩
    obtain ⟨s2,t2⟩ := t2
    have := low_dead (base := base) (kap := kap) (v := 0) (z := z+sl) cl.1 (by push_cast; ring) (by omega) k kc _ _ t2
    push_cast at this
    omega
  · rcases cp with cp | cp
    · omega
    · rw [taken_used (by omega : c ≤ k) (cp s cl)] at t
      exact absurd t (by simp)
end Priced
