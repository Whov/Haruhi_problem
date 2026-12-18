import Large562
namespace Cover562
open CycleArithmetic560 DeckIndex560 Large562
set_option maxHeartbeats 2000000

theorem small_ok (h j : Nat) (hj : j<L h) :
    smallDeck j≤18*h+4 ∧ CycleMap560.small (smallDeck j) := by
  unfold L at hj
  unfold smallDeck
  split <;> simp only [CycleMap560.small] <;> omega

theorem large_ok (h j : Nat) (hh : 1≤h) (hj : j<M h) :
    largeDeck h j≤18*h+4 ∧ ¬CycleMap560.small (largeDeck h j) := by
  unfold M at hj
  unfold largeDeck
  split
  · simp only [CycleMap560.small]; omega
  · split
    · simp only [CycleMap560.small]; omega
    · split
      · simp only [CycleMap560.small]; omega
      · split
        · simp only [CycleMap560.small]
          unfold delta
          split <;> try omega
          split <;> try omega
          split <;> omega
        · simp only [CycleMap560.small]; omega

theorem small_covers (h i : Nat) (hi : i≤18*h+4) (sm : CycleMap560.small i) :
    ∃ j<L h, smallDeck j=i := by
  obtain ⟨a,r|r⟩ := sm
  · refine ⟨2*(i/9), by unfold L; omega,?_⟩
    have q : (2*(i/9))/2=i/9 := by omega
    have z : (2*(i/9))%2=0 := by omega
    simp only [smallDeck,q,z,ite_true]
    omega
  · refine ⟨2*(i/9)+1,by unfold L; omega,?_⟩
    have q : (2*(i/9)+1)/2=i/9 := by omega
    have z : (2*(i/9)+1)%2=1 := by omega
    simp only [smallDeck,q,z,show ¬(1:Nat)=0 by decide,if_false]
    omega

private theorem slab_place (h q d : Nat) (hq : q<2*h) (hd : d<4) :
    ∃ j<M h, largeDeck h j=9*q+delta d := by
  let j := 6*h+2+4*q+d
  refine ⟨j,by unfold M j; omega,?_⟩
  have e : j-(6*h+2)=4*q+d := by unfold j; omega
  have div : (4*q+d)/4=q := by omega
  have mod : (4*q+d)%4=d := by omega
  simp only [largeDeck,if_neg (by unfold j; omega : j≠0),
    if_neg (by unfold j; omega : ¬j≤6*h),if_neg (by unfold j; omega : j≠6*h+1),
    if_pos (by unfold j; omega : j<14*h+2),e,div,mod]

theorem large_covers (h i : Nat) (hh : 1≤h) (hp : 0<i) (hi : i≤18*h+4)
    (sm : ¬CycleMap560.small i) : ∃ j<M h, largeDeck h j=i := by
  rcases (show i=1 ∨ i=2 ∨ i=3 ∨ (6≤i ∧ i%3=0) ∨
    (4≤i ∧ i%9=5) ∨ (4≤i ∧ i%9=7) ∨ (4≤i ∧ i%9=1) ∨ (4≤i ∧ i%9=2) by
      simp only [CycleMap560.small] at sm; omega) with a|a|a|a|a|a|a|a
  · subst i; exact ⟨0,by unfold M; omega,rfl⟩
  · subst i; exact ⟨14*h+2,by unfold M; omega,by simp (disch := omega) [largeDeck] <;> (repeat first | omega | split)⟩
  · subst i
    refine ⟨6*h+1,by unfold M;omega,?_⟩
    simp only [largeDeck,if_neg (by omega : 6*h+1≠0),if_neg (by omega : ¬6*h+1≤6*h),ite_true]
  · let j := i/3-1
    refine ⟨j,by unfold M j; omega,?_⟩
    simp only [largeDeck,if_neg (by unfold j;omega : j≠0),if_pos (by unfold j;omega : j≤6*h)]
    unfold j
    omega
  · obtain ⟨j,hj,e⟩ := slab_place h (i/9) 0 (by omega) (by decide)
    exact ⟨j,hj,by rw [e];simp [delta];omega⟩
  · obtain ⟨j,hj,e⟩ := slab_place h (i/9) 1 (by omega) (by decide)
    exact ⟨j,hj,by rw [e];simp [delta];omega⟩
  · obtain ⟨j,hj,e⟩ := slab_place h (i/9-1) 2 (by omega) (by decide)
    exact ⟨j,hj,by rw [e];simp [delta];omega⟩
  · obtain ⟨j,hj,e⟩ := slab_place h (i/9-1) 3 (by omega) (by decide)
    exact ⟨j,hj,by rw [e];simp [delta];omega⟩
#print axioms small_covers
#print axioms large_covers
end Cover562
