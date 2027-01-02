import PMach2
import PWalk

/-! What a successful run of the loop says about real chains. -/
set_option linter.all false
set_option linter.deprecated false
namespace Priced
open CoverToChains SuperpermLowerBounds Hunter PreimageChain IntervalBound

theorem firsts_ok {F : Net} {S : Quick} {n : Nat} (small : n ≤ 65536) {s₀ : ByteArray} {base kap top : UInt64}
    (htop : top.toNat < 2^30) (y : Nat) : ∀ (st : Array Nat), y ≤ n → SInv F S n s₀ top st.toList.reverse s₀ →
      SInv F S n s₀ top (firsts y st).toList.reverse s₀ ∧
      (SGood F S s₀ base kap top (firsts y st).toList.reverse s₀ → SGood F S s₀ base kap top st.toList.reverse s₀ ∧
        ∀ i < y, ∀ m, RowFrom F base.toNat kap.toNat (top.toNat-kap.toNat) m i 0 (0 - kap.toNat) s₀) := by
  induction y with
  | zero => intro st _ h; exact ⟨h, fun g => ⟨g, fun i hi => absurd hi (Nat.not_lt_zero _)⟩⟩
  | succ y ih =>
    intro st hy h
    have ey : y.toUInt64.toNat = y := Nat.mod_eq_of_lt (by omega)
    obtain ⟨a,b,c,d⟩ := item_out' (y := y.toUInt64) (e := 0) (v := 0) (tag := 245) (n := n) small htop (by omega) (by decide)
      (Nat.zero_le _) (by decide)
    have l : (st.push (item y.toUInt64 0 0 245)).toList.reverse = item y.toUInt64 0 0 245 :: st.toList.reverse := by simp
    obtain ⟨p,q⟩ := ih (st.push (item y.toUInt64 0 0 245)) (by omega) (by
      rw [l, SInv, a, b, c, d]
      exact ⟨⟨by omega,by decide,Nat.zero_le _,Or.inl rfl,fun i hi => absurd hi (Nat.not_lt_zero _),fun i => Or.inl rfl⟩,h⟩)
    refine ⟨p,fun g => ?_⟩
    obtain ⟨g1,g2⟩ := q g
    rw [l, SGood, a, b, c, ey] at g1
    refine ⟨g1.2,?_⟩
    intro i hi
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h1|rfl
    · exact g2 i h1
    · exact g1.1

theorem gapM_ok {F : Net} {S : Quick} {n : Nat} (ok : quickOK F S n = true) {s₀ : ByteArray} {base kap top : Nat}
    (hb : base ≤ 1000) (htop : top < 2^30) (hk : kap ≤ top) (go : bad (gapM F S base kap top n s₀) = false) :
    ∀ y < n, ∀ m, RowFrom F base kap ((top:Int)-kap) m y 0 (0 - kap) s₀ := by
  have Q := quick_facts ok
  have n1 : base.toUInt64.toNat = base := Nat.mod_eq_of_lt (by omega)
  have n2 : kap.toUInt64.toNat = kap := Nat.mod_eq_of_lt (by omega)
  have n3 : top.toUInt64.toNat = top := Nat.mod_eq_of_lt (by omega)
  obtain ⟨inv,g⟩ := firsts_ok (F := F) (S := S) (n := n) (base := base.toUInt64) (kap := kap.toUInt64) (top := top.toUInt64) (s₀ := s₀)
    Q.small (by omega) n #[] (le_refl _) trivial
  unfold gapM at go
  try dsimp only at go
  generalize firsts n #[] = st at *
  have fin : SGood F S s₀ base.toUInt64 kap.toUInt64 top.toUInt64 st.toList.reverse s₀ := by
    cases l : st.toList.reverse with
    | nil => trivial
    | cons a t =>
      obtain ⟨p1,p2,p3⟩ := top_pop l
      rw [l, SInv] at inv
      rw [p2] at go
      rw [SGood]
      have wd := Q.word _ inv.1.hy (itemE a.toUInt64).toNat (by have := inv.1.he; omega)
      rw [u64_nat, u64_nat] at wd
      have := mach_ok Q (base := base.toUInt64) (kap := kap.toUInt64) (top := top.toUInt64) (by omega) (by omega) (by omega)
        1000000000000 st.pop _ _ _ _ _ s₀ inv.1 wd (by rw [p3]; exact inv.2) (by rw [n1, n2]; exact go)
      rw [p3] at this
      exact this
  have := (g fin).2
  rwa [n1, n2, n3] at this

theorem good_walk {base kap : Int} {G : Int} {s₀ : ByteArray} (size : s₀.size = 5040)
    (L : List R) {n : Nat} {x : R} {z : Int} {s : ByteArray} {O : Vtx 8 → Prop} (lx : 1 ≤ x.len)
    (ok : GoodSt netF base kap G n (idx x.lastEntry) z s) (hn : L.length ≤ n)
    (rep : Rep s₀ s (fun o => o ∈ x.entries ∨ O o)) (h : Loose s₀ (fun o => o ∈ x.entries ∨ O o) L)
    (fo : Follows fwd x L) (hz : z ≤ G)
    (pos : ∀ a b, L = a ++ b → a ≠ [] → 0 < z + total' (score base (-kap) s₀) a) :
    z + total' (score base (-kap) s₀) L ≤ G := by
  induction L generalizing n x z s O with
  | nil => simp only [total', List.map_nil, List.sum_nil]; omega
  | cons y t ih =>
    cases n with
    | zero => simp at hn
    | succ n =>
      obtain ⟨j,hj,e⟩ := fwd.suc_ok x y fo.1 (next_apart lx h)
      obtain ⟨s',a,r,l⟩ := row_step (d := fwd) (base := base) (off := -kap) (z := z) size rep h
      have sz := h.lens y (by simp)
      have e' : at' netF.suc (5*idx x.lastEntry+j) = idx y.entry := e
      have p1 := pos [y] t rfl (by simp)
      simp only [total', List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Int.add_zero] at p1
      rw [GoodSt] at ok
      obtain ⟨ub,st⟩ := ok j hj (y.len-1) (by omega) _ s' (by rw [e', Int.sub_eq_add_neg]; exact a) p1
      rw [e', show at' netF.lst (7*idx y.entry+(y.len-1)) = idx y.lastEntry from l] at st
      have := ih (O := fun o => o ∈ x.entries ∨ O o) sz.1 st (by simpa using hn) r h.tail fo.2 ub
        (by
          intro a b hab ne
          have := pos (y::a) b (by rw [hab]; rfl) (by simp)
          simpa only [total', List.map_cons, List.sum_cons, Int.add_assoc] using this)
      simpa only [total', List.map_cons, List.sum_cons, Int.add_assoc] using this

/-- The loop gives the same bound as `gap_all`. -/
theorem mach_all {S : Quick} {base kap top : Nat} {G : Int} (hb : base ≤ 1000) (pk : quickOK netF S bk.words.size = true)
    (ht : top < 2^30) (hG : (top:Int) = kap + G) (h0 : 0 ≤ G) {s₀ : ByteArray} (size : s₀.size = 5040)
    (ok : bad (gapM netF S base kap top bk.words.size s₀) = false)
    {L : List R} (h : Loose s₀ (fun _ => False) L)
    (fo : ∀ y t, L = y::t → Follows fwd y t)
    (pos : ∀ a b, L = a ++ b → a ≠ [] → 0 < total' (score base (-kap) s₀) a) :
    total' (score base (-kap) s₀) L ≤ G := by
  cases L with
  | nil => simpa [total'] using h0
  | cons y t =>
    have sz := h.lens y (by simp)
    obtain ⟨s',a,r,l⟩ := row_step (d := fwd) (base := base) (off := -kap) (z := 0) size
      (s := s₀) (O := fun _ => False) (fun _ _ _ => rfl) h
    have p1 := pos [y] t rfl (by simp)
    simp only [total', List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Int.add_zero] at p1
    have g := gapM_ok pk hb ht (by omega) ok (idx y.entry) (code_idx y.entry).2 t.length (y.len-1) (by omega) _ s'
      (by rw [Int.sub_eq_add_neg]; exact a) (by rw [Int.zero_add]; exact p1)
    rw [show ((top:Int)-kap) = G by omega, Nat.zero_add,
      show at' netF.lst (7*idx y.entry+(y.len-1)) = idx y.lastEntry from l, Int.zero_add] at g
    have := good_walk (O := fun _ => False) size t sz.1 g.2 (le_refl _) r h.tail (fo y t rfl) g.1
      (by
        intro a b hab ne
        have := pos (y::a) b (by rw [hab]; rfl) (by simp)
        simpa only [total', List.map_cons, List.sum_cons] using this)
    simpa only [total', List.map_cons, List.sum_cons] using this
end Priced
