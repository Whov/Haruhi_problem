import Seam488
namespace Window489
open SuperpermLowerBounds Escape460 Literal485 LocalRows486

theorem pairwise_inside {R : α → α → Prop} (L : List (List α))
    (h : L.flatten.Pairwise R) (P : List α) (hp : P ∈ L) : P.Pairwise R := by
  induction L with
  | nil => simp at hp
  | cons Q T ih =>
    rw [List.flatten_cons,List.pairwise_append] at h
    rcases List.mem_cons.mp hp with rfl | ht
    · exact h.1
    · exact ih h.2.1 ht

abbrev pieces := List (List (List Nat))

def size (L : pieces) (i : Nat) := (L[i]?.getD []).length

def entry (L : pieces) (i : Nat) := ((L[i]?.getD [])[0]?).getD []

theorem row_piece {k : Nat} (hk : 3 ≤ k) {L : pieces} (h : S.IsWChain k L)
    (i : Nat) (hi : i < L.length) :
    let P := L[i]
    ∃ p a, p.length = k-1 ∧ entry L i = p++[a] ∧
      ∀ u (hu : u < P.length), P[u] = atOffset p a u := by
  dsimp only
  have hm : L[i] ∈ L := List.getElem_mem hi
  have hn := h.pieces_ne L[i] hm
  have pos := List.length_pos_of_ne_nil hn
  have hw := h.words L[i] hm L[i][0] (List.getElem_mem pos)
  have he : entry L i = L[i][0] := by simp [entry, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem pos]
  have hne : L[i][0] ≠ [] := by
    intro hz
    have hl := hw.2.1
    rw [hz] at hl
    simp at hl
    omega
  let p := L[i][0].dropLast
  let a := L[i][0].getLast hne
  have hr : L[i][0] = p++[a] := (List.dropLast_append_getLast hne).symm
  have hlen := congrArg List.length hr
  rw [hw.2.1] at hlen
  have hp : p.length = k-1 := by simp at hlen; omega
  have hd := S.door_chain hk L[i] (h.words L[i] hm) (h.doors L[i] hm)
    (pairwise_inside L h.classes L[i] hm)
  exact ⟨p,a,hp,he.trans hr,Seam488.piece_getElem_rot (by omega) L[i] p a hp hd pos hr⟩

theorem size_valid {L : pieces} (i : Nat) (hi : i < L.length) :
    size L i = L[i].length := by simp [size,List.getElem?_eq_getElem hi]

theorem indexed_noRot {k : Nat} (hk : 3 ≤ k) {L : pieces} (h : S.IsWChain k L) :
    NoRot (entry L) (size L) := by
  apply Flatten487.noRot_of_flatten_pairwise L
  · intro i hp
    by_contra! hi
    simp [size,List.getElem?_eq_none hi] at hp
  · intro i hi u hu
    rw [size_valid i hi] at hu
    obtain ⟨p,a,_,he,hr⟩ := row_piece hk h i hi
    rw [he,atRow_last,← hr u hu]
    exact List.getElem_mem hu
  · exact h.classes.imp (fun hne r hr => hne ⟨r,hr⟩)

theorem indexed_step {k : Nat} (hk : 3 ≤ k) {L : pieces} (h : S.IsWChain k L)
    (i : Nat) (hj : i+1 < L.length) :
    ∃ t < 5, entry L (i+1) = step (k-1-size L i) t (entry L i) := by
  have hi : i < L.length := by omega
  have hmi := List.getElem_mem (l:=L) hi
  have hmj := List.getElem_mem (l:=L) hj
  have hP := h.pieces_ne L[i] hmi
  have hQ := h.pieces_ne L[i+1] hmj
  have posQ := List.length_pos_of_ne_nil hQ
  have posP := List.length_pos_of_ne_nil hP
  have hl := (List.isChain_iff_getElem.mp h.seams) i hj hP hQ
  obtain ⟨p,a,hp,he,hr⟩ := row_piece hk h i hi
  have hfin := hr (L[i].length-1) (by omega)
  rw [← List.getLast_eq_getElem hP] at hfin
  have hep : entry L (i+1) = L[i+1].head hQ := by
    simp [entry,List.getElem?_eq_getElem hj,List.getElem?_eq_getElem posQ,List.head_eq_getElem_zero]
  have hnr : ∀ r, (L[i].getLast hP).rotate r ≠ L[i+1].head hQ :=
    fun r hw => Flatten487.pairwise_cross L h.classes i (i+1) hj (by omega) _ _
      (List.getLast_mem hP) (List.head_mem hQ) ⟨r,hw⟩
  obtain ⟨t,ht,hs⟩ := Seam488.seam_from_first hk p a hp L[i].length posP (h.size_le L[i] hmi)
    (h.words L[i] hmi _ (List.getLast_mem hP))
    (h.words L[i+1] hmj _ (List.head_mem hQ)) hl hnr hfin
  exact ⟨t,ht,by rw [hep,hs,he,size_valid i hi]⟩

theorem actual_zero_run_cap {k : Nat} (hk : 3 ≤ k) {L : pieces} (h : S.IsWChain k L)
    (i m : Nat) (hend : i+m < L.length)
    (hE : ∀ j < m, entry L (i+j+1) = E (entry L (i+j))) :
    m ≤ k-3 := by
  obtain ⟨p,a,hp,he,_⟩ := row_piece hk h i (by omega)
  have hpne : p ≠ [] := by
    intro hh
    simp [hh] at hp
    omega
  let b := p.getLast hpne
  let q := p.dropLast
  have hpa : q ++ [b] = p := List.dropLast_append_getLast hpne
  have hq := congrArg List.length hpa
  simp at hq
  apply zero_repeat_in_rows q b a (entry L) (size L)
    (noCross_of_noRot (indexed_noRot hk h)) i m k (by omega) hk
  · rw [he,← hpa]
    simp [List.append_assoc]
  · exact hE
  · intro j hj
    have hj' : i+j < L.length := by omega
    rw [size_valid (i+j) hj']
    exact List.length_pos_of_ne_nil (h.pieces_ne _ (List.getElem_mem hj'))

#print axioms actual_zero_run_cap
#print axioms indexed_noRot
#print axioms indexed_step
end Window489
