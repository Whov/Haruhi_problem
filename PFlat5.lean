import PFlat4
import PMach3

/-! What a successful run of the loop with a memory says about real chains. -/
set_option linter.all false
set_option linter.deprecated false
namespace Priced
open CoverToChains SuperpermLowerBounds Hunter PreimageChain IntervalBound

theorem flat_facts {F : Net} {S : Quick} {n : Nat} (Q : QFacts F S n) (h : flatOK F n = true) :
    Inj F n ∧ ∀ y < n, ∀ e < 7, ∀ i < e, at' F.blk (7*y+i) ≠ at' F.blk (7*y+e) := by
  unfold flatOK at h
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq, bne_iff_ne] at h
  generalize (List.range (7*n)).foldl _ _ = A at h
  generalize (List.range (5*n)).foldl _ _ = B at h
  refine ⟨⟨?_,?_,Q.lt⟩,fun y hy e he i hi => ((h y hy).1 e he).2 i hi⟩
  · intro y hy y' hy' e he q
    rw [← ((h y hy).1 e he).1, ← ((h y' hy').1 e he).1, q]
  · intro y hy y' hy' j hj q
    rw [← (h y hy).2 j hj, ← (h y' hy').2 j hj, q]

theorem gapF_ok {F : Net} {S : Quick} {n : Nat} (ok : quickOK F S n = true) (fk : flatOK F n = true) {s₀ : ByteArray} {base kap top : Nat}
    (hb : base ≤ 1000) (ht : top < 8192) (hG : top - kap < 4096) (hk : kap ≤ top) (size : s₀.size = 5040)
    (go : bad (gapF F S base kap top n s₀) = false) :
    ∀ y < n, ∀ m, RowFrom F base kap ((top:Int)-kap) m y 0 (0 - kap) s₀ := by
  have Q := quick_facts ok
  obtain ⟨inj,dis⟩ := flat_facts Q fk
  have n1 : base.toUInt64.toNat = base := Nat.mod_eq_of_lt (by omega)
  have n2 : kap.toUInt64.toNat = kap := Nat.mod_eq_of_lt (by omega)
  have n3 : top.toUInt64.toNat = top := Nat.mod_eq_of_lt (by omega)
  have small := Q.small
  have pos := Q.pos
  have n4 : (n-1).toUInt64.toNat = n-1 := Nat.mod_eq_of_lt (by omega)
  have := flat_ok (s₀ := s₀) Q inj dis (base := base.toUInt64) (kap := kap.toUInt64) (top := top.toUInt64) (by omega) (by omega) (by omega) (by omega)
    1000000000000 #[] (Array.replicate (32*n) 0) (tabulate (fun _ => 255) 5040 ByteArray.empty) s₀ (n-1).toUInt64 0 7 0 0 0 0 (n-1).toUInt64 0 0
    (at64 S.recs (4*(n-1).toUInt64.toNat)) (Or.inr ⟨fun _ => ⟨0,0,0⟩,?_⟩ : _) (by rw [n1, n2]; exact go)
  rotate_left
  · rw [n1, n2, n3] at this; exact this
  · rw [n4]
    exact {
      com := {
        rows := ⟨fun i hi => absurd hi (Nat.not_lt_zero _),fun i hi => absurd hi (Nat.not_lt_zero _)⟩
        st := ⟨by omega,by decide,Or.inl ⟨rfl,rfl,rfl,rfl⟩⟩
        stk := rfl
        mem := by
          intro x hx i _ _ p
          have z : at64 (Array.replicate (32*n) 0) i = 0 := by unfold at64; split <;> simp
          rw [z] at p; exact absurd p (by decide)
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
      arr := {
        ss := rfl
        ds := by rw [size_tab, size]; rfl
        lk := fun c => Or.inl rfl
        u1 := fun i hi => absurd hi (Nat.not_lt_zero _)
        u2 := fun c ⟨k,hk,_⟩ => absurd hk (Nat.not_lt_zero _) }
      rt := by
        intro y' h1 h2
        rw [if_pos (show (0:UInt64).toNat = 0 from rfl)] at h2
        omega }

/-- The loop with a memory gives the same bound as `gap_all`. -/
theorem flat_all {S : Quick} {base kap top : Nat} {G : Int} (hb : base ≤ 1000) (pk : quickOK netF S bk.words.size = true)
    (fk : flatOK netF bk.words.size = true)
    (ht : top < 8192) (hG' : top - kap < 4096) (hG : (top:Int) = kap + G) (h0 : 0 ≤ G) {s₀ : ByteArray} (size : s₀.size = 5040)
    (ok : bad (gapF netF S base kap top bk.words.size s₀) = false)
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
    have g := gapF_ok pk fk hb ht hG' (by omega) size ok (idx y.entry) (code_idx y.entry).2 t.length (y.len-1) (by omega) _ s'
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
