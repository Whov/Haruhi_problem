import Chart558
namespace Chart558
theorem length_expand (rs : List (Nat × Bool)) :
    (rs.flatMap expand).length = count rs := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    simp only [List.flatMap_cons,List.length_append,ih,count,List.map_cons,List.sum_cons,expand,List.length_replicate]
    cases r.2 <;> simp [count,Nat.add_assoc]

theorem take_expand_of_append (rs p s : List (Nat × Bool)) (h : rs=p++s) (j : Nat)
    (hj : count p=j) : (rs.flatMap expand).take j = p.flatMap expand := by
  rw [h,List.flatMap_append]
  exact take_append_boundary _ _ _ ((length_expand p).trans hj)

theorem take_expand_split_run (p s : List (Nat × Bool)) (r : Nat × Bool)
    (j : Nat) (hj : j ≤ r.1) :
    ((p ++ r :: s).flatMap expand).take (count p+j) =
        (p ++ [(j,false)]).flatMap expand := by
  simp only [List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil]
  rw [show count p+j = (p.flatMap expand).length+j by rw [length_expand]]
  rw [List.take_length_add_append]
  unfold expand
  rw [List.append_assoc,List.take_append_of_le_length (by simpa using hj),List.take_replicate]
  simp [Nat.min_eq_left hj]

#print axioms take_expand_of_append
#print axioms take_expand_split_run
end Chart558

namespace Chart558
def program (g : Nat) (ts : List Nat) (last : Bool) : List (Nat × Bool) :=
  ts.flatMap (tile g) ++ if last then [(0,true)] else [(1,false)]

theorem take_cert (rs pre post : List (Nat × Bool)) (r : Nat × Bool)
    (j k : Nat) (shape : rs=pre++r::post) (fits : k ≤ r.1)
    (len : j=count pre+k) :
    (rs.flatMap expand).take j = (pre++[(k,false)]).flatMap expand := by
  rw [shape,len]
  exact take_expand_split_run pre post r k fits

theorem tile_expand (g t : Nat) :
    (tile g t).flatMap expand =
     (List.replicate (g*(2*g+1)-1-(if t=1 then 1 else 0)-1) false ++ [true]) ++
     (List.replicate (g-1-(if t=2 then 1 else 0)-1) false ++ [true]) := by
  simp [tile,chain,expand]

#print axioms take_cert
end Chart558

namespace Chart558
theorem bit_cert (rs pre post : List (Nat × Bool)) (r : Nat × Bool)
    (j k : Nat) (shape : rs=pre++r::post) (len : j=count pre+k)
    (fits : k < r.1 ∨ (k = r.1 ∧ r.2=true)) :
    (rs.flatMap expand)[j]? = some (decide (k = r.1)) := by
  rw [shape,List.flatMap_append,List.flatMap_cons]
  have h := length_expand pre
  rw [List.getElem?_append_right (by omega : (pre.flatMap expand).length ≤ j)]
  rw [show j-(pre.flatMap expand).length=k by omega]
  rcases fits with hf | ⟨hk,hr⟩
  · unfold expand
    rw [List.append_assoc,List.getElem?_append_left (by simpa using hf),
      List.getElem?_replicate_of_lt hf]
    simp [Nat.ne_of_lt hf]
  · unfold expand
    rw [List.append_assoc,List.getElem?_append_right (by simp [hk])]
    simp [hk,hr]

#print axioms bit_cert
end Chart558
