import Gap560
namespace GapClip563
def clip (cap : Nat) : List Nat → List Nat
 | [] => []
 | k :: ks => min k cap :: clip cap ks

theorem clip_len (M : Nat) (g : List Nat) : (clip M g).length=g.length := by
 induction g <;> simp_all [clip]

theorem clip_low (lo M : Nat) (g : List Nat) (h : Gap560.NoDoubleHigh lo g) :
    Gap560.NoDoubleHigh lo (clip M g) := by
  induction g with
  | nil => trivial
  | cons k ks ih =>
    cases ks with
    | nil => trivial
    | cons j js =>
      have htail := ih h.2
      exact ⟨h.1.imp (fun e => Nat.le_trans (Nat.min_le_left ..) e)
          (fun e => Nat.le_trans (Nat.min_le_left ..) e), htail⟩

theorem clip_mem (M : Nat) (g : List Nat) : ∀ k∈clip M g, k≤M := by
  induction g with
  | nil => simp [clip]
  | cons k ks ih =>
    intro j hj
    simp only [clip,List.mem_cons] at hj
    rcases hj with rfl|h
    · exact Nat.min_le_right .. 
    · exact ih j h
 
def tailCap (M : Nat) : List Nat → Prop
 | [] => True
 | [k] => k≤M+1
 | k :: j :: js => k≤M ∧ tailCap M (j::js)

theorem tail_sum (M : Nat) (g : List Nat) (h : tailCap M g) :
    g.sum ≤ (clip M g).sum+1 := by
  induction g with
  | nil => simp [clip]
  | cons k ks ih =>
    cases ks with
    | nil =>
      change k≤M+1 at h
      simp [clip]
      omega
    | cons j js =>
      obtain ⟨hk,ht⟩ := h
      have hh := ih ht
      change k+(j::js).sum≤min k M+(clip M (j::js)).sum+1
      rw [Nat.min_eq_left hk]
      omega

theorem paired (lo M : Nat) (g : List Nat)
    (hl : lo≤M) (h1 : g.headD 0 ≤ M+1)
    (h2 : tailCap M g.tail) (low : Gap560.NoDoubleHigh lo g) :
    2*g.sum ≤ (M+lo)*(g.length-1)+2*M+4 := by
  have hsum : g.sum ≤ (clip M g).sum+2 := by
    cases g with
    | nil => simp [clip]
    | cons k ks =>
      have hh := tail_sum M ks h2
      change k≤M+1 at h1
      change k+ks.sum≤min k M+(clip M ks).sum+2
      omega
  have hb := Gap560.paired lo M hl (clip M g) (clip_mem M g) (clip_low lo M g low)
  rw [clip_len] at hb
  omega

#print axioms paired
end GapClip563
