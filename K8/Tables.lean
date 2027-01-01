import K8.Checks

/-! What the checks of the block table say. -/
namespace K8
set_option exponentiation.threshold 40000
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

theorem not_t {a : Bool} : a.not = true ↔ a = false := by cases a <;> simp

theorem tab_of (hI : ∀ a < 960*6, chkI a = true) (hN : ∀ x < 2520*16, chkN x = true) : Tab trF tsF := by
  have I : ∀ a < 5760, ∀ i < 7, 116 ≤ idt trF a i ∧ idt trF a i < 6848 ∧ 14 ≤ idt trF a i % 102 ∧ ∀ i' < i, idt trF a i' % 102 ≠ idt trF a i % 102 := by
    intro a ha i hi
    have h := all_ok (and_t.mp (hI a ha)).1 i hi
    simp only [ev_eq] at h
    obtain ⟨h1,h⟩ := and_t.mp h
    obtain ⟨h2,h⟩ := and_t.mp h
    obtain ⟨h3,h⟩ := and_t.mp h
    refine ⟨ble_t.mp h1,ble_t.mp h2,ble_t.mp h3,?_⟩
    intro i' hi' e
    have := not_t.mp (all_ok h i' hi')
    have e : (idt trF a i').mod 102 = (idt trF a i).mod 102 := e
    exact Bool.false_ne_true (this.symm.trans (beq_t.mpr e))
  have ne : ∀ a < 5760, ∀ i < 7, ∀ i' < 7, idt trF a i % 102 = idt trF a i' % 102 → i = i' := by
    intro a ha i hi i' hi' e
    rcases Nat.lt_trichotomy i i' with q|q|q
    · exact absurd e ((I a ha i' hi').2.2.2 i q)
    · exact q
    · exact absurd e.symm ((I a ha i hi).2.2.2 i' q)
  have sc : ∀ x < 40320, ∀ j < 5, sct tsF x j < 40320 := by
    intro x hx j hj
    have h := all_ok (hN x hx) j hj
    simp only [ev_eq] at h
    exact ble_t.mp (and_t.mp h).1
  have near : ∀ x < 40320, ∀ j < 5, ∀ j' < j, ∀ i < 7, ∀ i' < 7,
    idt trF (sct tsF x j / 7) i % 102 = idt trF (sct tsF x j' / 7) i' % 102 → idt trF (sct tsF x j / 7) i = idt trF (sct tsF x j' / 7) i' := by
    intro x hx j hj j' hj' i hi i' hi' e
    have h := all_ok (hN x hx) j hj
    simp only [ev_eq] at h
    have h := beq_t.mp (all_ok (and_t.mp h).2 j' hj')
    have la := sc x hx j hj
    have lb := sc x hx j' (by omega)
    change (FM trF (sct tsF x j / 7) &&& FM trF (sct tsF x j' / 7)) % (2^102-1) = (FM trF (sct tsF x j / 7) % (2^102-1)) &&& (FM trF (sct tsF x j' / 7) % (2^102-1)) at h
    have la : sct tsF x j / 7 < 5760 := by omega
    have lb : sct tsF x j' / 7 < 5760 := by omega
    generalize sct tsF x j / 7 = a at *
    generalize sct tsF x j' / 7 = b at *
    have fo : ∀ a < 5760, ∀ N : Nat, (∀ p, N.testBit p = true → (FM trF a).testBit p = true) → 
        ∀ q, (N % (2^102-1)).testBit q = true ↔ ∃ p, N.testBit p = true ∧ p % 102 = q := by
      intro a ha N sub
      refine fold (D := 102) (q0 := 13) (by decide) N ?_ ?_
      · intro p p' hp hp' e
        obtain ⟨i,hi,rfl⟩ := (FM_bit _ _ _).mp (sub _ hp)
        obtain ⟨i',hi',rfl⟩ := (FM_bit _ _ _).mp (sub _ hp')
        rw [ne a ha i hi i' hi' e]
      · intro p hp
        obtain ⟨i,hi,rfl⟩ := (FM_bit _ _ _).mp (sub _ hp)
        have := (I a ha i hi).2.2.1
        omega
    have A := (fo a la _ (fun _ h => h) (idt trF a i % 102)).mpr ⟨_,(FM_bit _ _ _).mpr ⟨i,hi,rfl⟩,rfl⟩
    have B := (fo b lb _ (fun _ h => h) (idt trF a i % 102)).mpr ⟨_,(FM_bit _ _ _).mpr ⟨i',hi',rfl⟩,e.symm⟩
    have C := congrArg (fun X => Nat.testBit X (idt trF a i % 102)) h
    simp only [Nat.testBit_and, A, B, Bool.and_true] at C
    obtain ⟨p,hp,r⟩ := (fo a la _ (fun p h => by rw [Nat.testBit_and, Bool.and_eq_true] at h; exact h.1) _).mp C
    rw [Nat.testBit_and, Bool.and_eq_true] at hp
    obtain ⟨k,hk,rfl⟩ := (FM_bit _ _ _).mp hp.1
    obtain ⟨k',hk',f⟩ := (FM_bit _ _ _).mp hp.2
    have u := ne a la k hk i hi r
    have v := ne b lb k' hk' i' hi' (by rw [f, r, e])
    subst u; subst v
    exact f.symm
  refine ⟨fun a ha i hi => (I a ha i hi).1, fun a ha i hi => (I a ha i hi).2.1, fun a ha i hi => (I a ha i hi).2.2.1, ne, sc, ?_⟩
  intro x hx j hj j' hj' i hi i' hi' e
  rcases Nat.lt_trichotomy j j' with q|q|q
  · exact (near x hx j' hj' j q i' hi' i hi e.symm).symm
  · subst q
    have := sc x hx j hj
    rw [ne _ (by omega) i hi i' hi' e]
  · exact near x hx j hj j' q i hi i' hi' e
end K8
