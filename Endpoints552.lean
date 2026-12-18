import Loss549
namespace Endpoints552
open Loss549
def endpointLoss (P : ℕ) : ℚ := 6+4/P
theorem endpoints {α : Type} (P C : ℕ) (hP : 2≤P) (hC : 1≤C)
    (xs : List α) (size : α → ℕ)
    (hRun : ∀ l r, xs.map size ≠ l++List.replicate P C++r)
    (hcap : ∀ x∈xs, size x≤C+2)
    (hinside : ∀ l r x, xs=l++x::r → l≠[] → r≠[] →
      size x=C ∨ size x+2≤C) :
    ((xs.map size).sum:ℚ) ≤ ((C:ℚ)-2/P)*(xs.length:ℚ)+ endpointLoss P := by
  have hpQ : (2:ℚ)≤P := by exact_mod_cast hP
  have hcQ : (1:ℚ)≤C := by exact_mod_cast hC
  have hv : 0 ≤ (2:ℚ)/P := by positivity
  have heq : endpointLoss P = 6+2*(2/(P:ℚ)) := by unfold endpointLoss; ring
  rw [heq]
  cases xs with
  | nil => simp <;> positivity
  | cons a rest =>
    by_cases hrest : rest=[]
    · subst rest
      have ha : (size a:ℚ)≤C+2 := by exact_mod_cast hcap a (by simp)
      simp
      linarith
    let b := rest.getLast hrest
    let mid := rest.dropLast
    have he : a::rest = [a]++mid++[b] := by
      simpa only [List.singleton_append,List.cons_append,List.nil_append,b,mid] using
        congrArg (List.cons a) (List.dropLast_append_getLast hrest).symm
    have hin (x) (hx : x∈mid) : size x=C ∨ size x+2≤C := by
      obtain ⟨pre,post,hh⟩ := List.mem_iff_append.mp hx
      apply hinside ([a]++pre) (post++[b]) x _ (by simp) (by simp)
      simp [he,hh,List.append_assoc]
    have hm := average P C (by omega) (mid.map size) (by
      intro z hz
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hz
      rcases hin x hx with h|h <;> omega) (by
      intro z hz hn
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hz
      exact (hin x hx).resolve_left hn) (by
      intro pre post hp
      apply hRun ([size a]++pre) (post++[size b])
      simp [he,hp,List.append_assoc])
    have ha : (size a:ℚ)≤C+2 := by exact_mod_cast hcap a (by simp)
    have hb : (size b:ℚ)≤C+2 := by exact_mod_cast hcap b (by simp [he])
    conv_lhs => rw [he]
    conv_rhs => rw [he]
    simp only [List.map_append,List.map_cons,List.map_nil,List.sum_append,List.sum_cons,
      List.sum_nil,add_zero,List.length_append,List.length_singleton,List.length_map,
      Nat.cast_add,Nat.cast_one] at hm ⊢
    ring_nf at hm ⊢
    linarith

#print axioms endpoints
end Endpoints552
