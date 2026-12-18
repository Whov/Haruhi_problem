import Stream495
namespace Macro496
open Stream495 Window489 Literal485 SuperpermLowerBounds
def expandSym (m d t : Nat) : List (Nat × Nat) := List.replicate m (0,4) ++ [(d,t)]
/-- Greedily split a raw transition list `ts` into macro-tokens `[(m, d, t), ...]`
plus a trailing count `m_tail` of `(0, 4)` pieces. -/
def splitMacroAux : Nat → List (Nat × Nat) → List (Nat × Nat × Nat) × Nat
  | acc, [] => ([], acc)
  | acc, (d, t) :: rest =>
    if d == 0 && t == 4 then splitMacroAux (acc + 1) rest
    else
      let (ms, mt) := splitMacroAux 0 rest
      ((acc, d, t) :: ms, mt)

def expandMacroList (ms : List (Nat × Nat × Nat)) : List (Nat × Nat) :=
  ms.flatMap fun (m, d, t) => expandSym m d t

theorem splitMacroAux_expand :
    ∀ (acc : Nat) (ts : List (Nat × Nat)),
      let (ms, mt) := splitMacroAux acc ts
      List.replicate acc (0, 4) ++ ts = expandMacroList ms ++ List.replicate mt (0, 4)
  | acc, [] => by simp [splitMacroAux, expandMacroList]
  | acc, (d, t) :: rest => by
    simp only [splitMacroAux]
    by_cases h : d = 0 ∧ t = 4
    · rcases h with ⟨rfl, rfl⟩
      simp only [beq_self_eq_true, Bool.and_self, ↓reduceIte]
      have ih := splitMacroAux_expand (acc + 1) rest
      simpa [List.replicate_succ', List.append_assoc] using ih
    · have hne : (d == 0 && t == 4) = false := by
        cases hd : (d == 0) <;> cases ht : (t == 4) <;> simp_all
      simp only [hne, Bool.false_eq_true, ↓reduceIte]
      have ih := splitMacroAux_expand 0 rest
      cases hs : splitMacroAux 0 rest with
      | mk ms mt =>
        rw [hs] at ih
        simp only [expandMacroList, List.flatMap_cons, expandSym, List.append_assoc,
          List.singleton_append]
        simpa [expandMacroList, expandSym] using ih

theorem splitMacroAux_props :
    ∀ (acc : Nat) (ts : List (Nat × Nat)),
      (∀ dt ∈ ts, dt.2 < 5) →
      let (ms, _mt) := splitMacroAux acc ts
      ∀ x ∈ ms, ¬ (x.2.1 = 0 ∧ x.2.2 = 4) ∧ x.2.2 < 5
  | _, [], _ => by simp [splitMacroAux]
  | acc, (d, t) :: rest, ht5 => by
    simp only [splitMacroAux]
    have ht5' : ∀ dt ∈ rest, dt.2 < 5 := fun dt hdt => ht5 dt (List.mem_cons_of_mem _ hdt)
    by_cases h : d = 0 ∧ t = 4
    · rcases h with ⟨rfl, rfl⟩
      simp only [beq_self_eq_true, Bool.and_self, ↓reduceIte]
      exact splitMacroAux_props (acc + 1) rest ht5'
    · have hne : (d == 0 && t == 4) = false := by
        cases hd : (d == 0) <;> cases ht : (t == 4) <;> simp_all
      simp only [hne, Bool.false_eq_true, ↓reduceIte]
      have ih := splitMacroAux_props 0 rest ht5'
      cases hs : splitMacroAux 0 rest with
      | mk ms mt =>
        rw [hs] at ih
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact ⟨h, ht5 (d, t) List.mem_cons_self⟩
        · exact ih x hx'

theorem raw_modes {n : Nat} {L : pieces} (hk : 3 ≤ n) (h : S.IsWChain n L) :
    ∀ dt ∈ raw hk h, dt.2 < 5 := by
  intro dt hd
  obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp hd
  rw [← he]
  exact (raw_get hk h i hi).2.1

theorem macro_cap {n : Nat} {L : pieces} (hk : 3 ≤ n) (h : S.IsWChain n L)
    (ms : List (Nat × Nat × Nat)) (tail : Nat)
    (eq : raw hk h = expandMacroList ms ++ List.replicate tail (0,4)) :
    ∀ x ∈ ms, x.1 ≤ n-3 := by
  intro x hx
  obtain ⟨a,b,he⟩ := List.append_of_mem hx
  obtain ⟨m,d,t⟩ := x
  let pre := expandMacroList a
  let post := expandMacroList b ++ List.replicate tail (0,4)
  have hc : raw hk h = pre ++ List.replicate m (0,4) ++ (d,t)::post := by
    simpa [he,pre,post,expandMacroList,expandSym,List.append_assoc] using eq
  have hlen := congrArg List.length hc
  simp at hlen
  have hsteps := (sweep_at hk h pre post m d t hc).1
  exact actual_zero_run_cap hk h pre.length m (by omega) hsteps

theorem tail_cap {n : Nat} {L : pieces} (hk : 3 ≤ n) (h : S.IsWChain n L)
    (pre : List (Nat × Nat)) (tail : Nat) (hne : L ≠ [])
    (eq : raw hk h = pre ++ List.replicate tail (0,4)) : tail ≤ n-3 := by
  have hlen := congrArg List.length eq
  simp at hlen
  have hpos := List.length_pos_of_ne_nil hne
  apply actual_zero_run_cap hk h pre.length tail (by omega)
  intro j hj
  have hp : pre.length+j < (raw hk h).length := by rw [raw_length]; omega
  have hp' : pre.length+j < (pre ++ List.replicate tail (0,4)).length := by simp; omega
  have z : (pre ++ List.replicate tail (0,4))[pre.length+j]'hp' = (0,4) := by
    rw [List.getElem_append_right (by omega)]
    simp
  have hz : (raw hk h)[pre.length+j]'hp = (0,4) := by simpa only [eq] using z
  have hw := (raw_get hk h _ hp).2.2
  rw [hz] at hw
  exact hw

theorem macros_of_source {n : Nat} {L : pieces} (hk : 3 ≤ n) (h : S.IsWChain n L)
    (hne : L ≠ []) :
    ∃ ms tail,
      raw hk h = expandMacroList ms ++ List.replicate tail (0,4) ∧
      tail ≤ n-3 ∧ ∀ x ∈ ms, x.1 ≤ n-3 ∧ ¬ (x.2.1 = 0 ∧ x.2.2 = 4) ∧ x.2.2 < 5 := by
  obtain ⟨ms,tail,hpair⟩ : ∃ ms tail, splitMacroAux 0 (raw hk h) = (ms,tail) := by
    rcases splitMacroAux 0 (raw hk h) with ⟨ms,tail⟩
    exact ⟨ms,tail,rfl⟩
  have he := splitMacroAux_expand 0 (raw hk h)
  rw [hpair] at he
  simp only [List.replicate_zero,List.nil_append] at he
  have hp := splitMacroAux_props 0 (raw hk h) (raw_modes hk h)
  rw [hpair] at hp
  exact ⟨ms,tail,he,tail_cap hk h _ _ hne he,fun x hx => ⟨macro_cap hk h ms tail he x hx,hp x hx⟩⟩

theorem expanded_length (ms : List (Nat × Nat × Nat)) :
    (expandMacroList ms).length = (ms.map fun x => x.1 + 1).sum := by
  induction ms with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨m,d,t⟩ := x
    simp [expandMacroList,expandSym] at ih ⊢
    omega

theorem expanded_sum (ms : List (Nat × Nat × Nat)) :
    ((expandMacroList ms).map Prod.fst).sum = (ms.map fun x => x.2.1).sum := by
  induction ms with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨m,d,t⟩ := x
    simp [expandMacroList,expandSym,List.map_replicate] at *
    assumption

theorem macro_counts {n : Nat} {L : pieces} (hk : 3 ≤ n) (h : S.IsWChain n L)
    (hne : L ≠ []) (ms : List (Nat × Nat × Nat)) (tail : Nat)
    (he : raw hk h = expandMacroList ms ++ List.replicate tail (0,4)) :
    (S.wdef n L).length = (ms.map fun x => x.1+1).sum + tail + 1 ∧
    (S.wdef n L).sum = (ms.map fun x => x.2.1).sum + deficit n L (L.length-1) := by
  rw [← deficit_account hk h hne, he]
  simp [expanded_length,expanded_sum,List.map_replicate,Nat.add_assoc]

#print axioms macro_counts
#print axioms macros_of_source
end Macro496
