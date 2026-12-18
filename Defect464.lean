import Assembly448
namespace Defect464
open FixedHeld447 Assembly448 Function

theorem walk_app {α : Type} (p : List α) (a b : List Nat) :
    walk p (a++b)=walk (walk p a) b := by simp [walk,List.foldl_append]

theorem adv_zero {α : Type} (p : List α) (a : α) :
    advance (p++[a]) 0 = p.rotate 1 ++ [a] := by
  cases p with
  | nil => simp [advance,rotateToSeam]
  | cons x xs =>
    unfold advance rotateToSeam
    rw [show ((x::xs)++[a]).length-1-0=(x::xs).length by simp]
    rw [List.rotate_append_length_eq]
    simp [List.rotate_cons_succ,List.append_assoc]

theorem zeros {α : Type} (p : List α) (a : α) (i : Nat) :
    walk (p++[a]) (List.replicate i 0) = p.rotate i ++ [a] := by
  rw [raw_zeros]
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply',ih,adv_zero,List.rotate_rotate]

theorem adv_two {α : Type} (p : List α) (a b c : α) :
    advance (p++[a,b,c]) 2 = c::(p++[b,a]) := by
  unfold advance rotateToSeam
  rw [show (p++[a,b,c]).length-1-2=p.length by simp]
  rw [List.rotate_append_length_eq]
  simp

def longWord (D : Nat) := List.replicate (D-2) 0 ++ [2]
def shortWord (D : Nat) := List.replicate (D-3) 0 ++ [2]
def suffixWord (D : Nat) := [2] ++ shortWord D

theorem longClosed {α : Type} (p : List α) (s u v w z : α) :
    walk (p++[s,u,v,w,z]) (longWord (p.length+4)) =
      [z,v,w]++p++[u,s] := by
  unfold longWord
  rw [walk_app]
  rw [show p++[s,u,v,w,z]=(p++[s,u,v,w])++[z] by simp [List.append_assoc], zeros]
  rw [show p.length+4-2=(p++[s,u]).length by simp]
  rw [show p++[s,u,v,w]=(p++[s,u])++[v,w] by simp [List.append_assoc]]
  rw [List.rotate_append_length_eq]
  have h : [v,w]++(p++[s,u])++[z]=([v,w]++p)++[s,u,z] := by simp [List.append_assoc]
  rw [h]
  change advance (([v,w]++p)++[s,u,z]) 2 = _
  rw [adv_two]
  simp [List.append_assoc]

theorem suffixClosed {α : Type} (p : List α) (r t s u v w z : α) :
    walk (p++[r,t,s,u,v,w,z]) (suffixWord (p.length+6)) =
      [v,s,u,w,z]++p++[t,r] := by
  unfold suffixWord shortWord
  rw [walk_app]
  rw [show p++[r,t,s,u,v,w,z]=(p++[r,t,s,u])++[v,w,z] by simp [List.append_assoc]]
  change walk (advance ((p++[r,t,s,u])++[v,w,z]) 2)
    (List.replicate (p.length+6-3) 0 ++ [2]) = _
  rw [adv_two,walk_app]
  rw [show z :: ((p++[r,t,s,u])++[w,v]) = (([z]++p++[r,t])++[s,u,w])++[v] by simp [List.append_assoc]]
  rw [zeros,show p.length+6-3=([z]++p++[r,t]).length by simp]
  rw [List.rotate_append_length_eq]
  rw [show [s,u,w]++([z]++p++[r,t])++[v]=([s,u,w,z]++p)++[r,t,v] by simp [List.append_assoc]]
  change advance (([s,u,w,z]++p)++[r,t,v]) 2 = _
  rw [adv_two]
  simp [List.append_assoc]

theorem suffix_precompose {α : Type} (D : Nat) (p : List α) (hp : p.length=D+1)
    (hD : 6 ≤ D) : walk p (suffixWord D) = walk (p.rotate (D-1)) (longWord D) := by
  have he : (p.take (D-6)) ++ p.drop (D-6) = p := List.take_append_drop ..
  have htail : (p.drop (D-6)).length = 7 := by simp [hp]; omega
  obtain ⟨r,t,s,u,v,w,z, hs⟩ : ∃ r t s u v w z, p.drop (D-6) = [r,t,s,u,v,w,z] := by
    obtain ⟨r, x, hr, hx⟩ := List.length_eq_succ_iff.mp htail
    obtain ⟨t, x, ht, hx⟩ := List.length_eq_succ_iff.mp hx
    obtain ⟨s, x, hs, hx⟩ := List.length_eq_succ_iff.mp hx
    obtain ⟨u, x, hu, hx⟩ := List.length_eq_succ_iff.mp hx
    obtain ⟨v, x, hv, hx⟩ := List.length_eq_succ_iff.mp hx
    obtain ⟨w, x, hw, hx⟩ := List.length_eq_succ_iff.mp hx
    obtain ⟨z, x, hz, hx⟩ := List.length_eq_succ_iff.mp hx
    exact ⟨r,t,s,u,v,w,z,by rw [←hr,←ht,←hs,←hu,←hv,←hw,←hz,List.length_eq_zero_iff.mp hx]⟩
  let q := p.take (D-6)
  have heq : p = q++[r,t,s,u,v,w,z] := by rw [←he, hs]
  have hq : q.length+6=D := by simp [q,hp]; omega
  have hr : p.rotate (D-1) = ([w,z]++q)++[r,t,s,u,v] := by
    rw [heq,show q++[r,t,s,u,v,w,z]=(q++[r,t,s,u,v])++[w,z] by simp [List.append_assoc]]
    rw [show D-1=(q++[r,t,s,u,v]).length by simp; omega,List.rotate_append_length_eq]
    simp [List.append_assoc]
  rw [hr,heq,←hq,suffixClosed]
  rw [show q.length+6=([w,z]++q).length+4 by simp, longClosed]
  simp [List.append_assoc]

def repeated (a : List Nat) (r : Nat) := (List.replicate r a).flatten

theorem repeated_succ (a : List Nat) (r : Nat) :
    repeated a (r+1) = a ++ repeated a r := by
  simp [repeated,List.replicate_succ]

theorem shift_cancel {α : Type} (D : Nat) (p : List α) (h : p.length = D+1) (hk : 6 ≤ D) :
    (p.rotate (D-1)).rotate 2 = p := by
  rw [List.rotate_rotate,show D-1+2=p.length by omega,List.rotate_length]

theorem defect_return {α : Type} (D r : Nat) (p : List α) (x : List Nat)
    (hp : p.length = D+1) (hD : 6 ≤ D)
    (period : walk (p.rotate (D-1)) (repeated (longWord D ++ x) (r+1)) =
      p.rotate (D-1)) :
    (walk p (suffixWord D ++ x ++ repeated (longWord D ++ x) r)).rotate 2 = p := by
  rw [List.append_assoc,walk_app,suffix_precompose D p hp hD,
    ←walk_app,←List.append_assoc,←repeated_succ,period]
  exact shift_cancel D p hp hD

theorem walk_repeated {α : Type} (p : List α) (w : List Nat) (r : Nat) :
    walk p (repeated w r) = ((fun q => walk q w)^[r]) p := by
  induction r generalizing p with
  | zero => rfl
  | succ r ih =>
    rw [repeated_succ,walk_app,ih,Function.iterate_succ_apply]

theorem any_label_return {α : Type} (p : List α) (w : List Nat) (r : Nat)
    (h : walk (List.range p.length) (repeated w r) = List.range p.length) :
    walk p (repeated w r) = p := by
  cases p with
  | nil =>
    have hn (a : List Nat) : walk ([] : List α) a = [] := by
      induction a with
      | nil => rfl
      | cons d ds ih =>
        change walk (advance ([] : List α) d) ds = []
        have hz : advance ([] : List α) d = [] := List.length_eq_zero_iff.mp (advance_length [] d)
        rw [hz,ih]
    exact hn _
  | cons a p =>
    let xs := a::p
    let f := fun (i : Nat) => xs[i]?.getD a
    have hf : (List.range xs.length).map f = xs := by
      apply List.ext_getElem (by simp)
      intro i hi hj
      simp [f, List.getElem?_eq_getElem hj]
    change walk xs (repeated w r) = xs
    conv_lhs => rw [←hf,walk_map,h,hf]

theorem rotate_block_word (a b : List Nat) (r : Nat) :
    repeated (a++b) r ++ a = a ++ repeated (b++a) r := by
  induction r with
  | zero => simp [repeated]
  | succ r ih =>
    rw [repeated_succ,repeated_succ, List.append_assoc,ih]
    simp [List.append_assoc]

theorem second_defect_return {α : Type} (D r : Nat) (p : List α) (a x : List Nat)
    (hp : p.length = D+1) (hD : 6 ≤ D)
    (period : walk (p.rotate (D-1)) (repeated ((longWord D ++ x) ++ a) (r+1)) =
      p.rotate (D-1)) :
    (walk p (suffixWord D ++ x ++ repeated (a ++ (longWord D ++ x)) r ++ a)).rotate 2 = p := by
  rw [List.append_assoc (suffixWord D ++ x),rotate_block_word]
  have he : (suffixWord D ++ x) ++ (a ++ repeated ((longWord D ++ x) ++ a) r) =
      suffixWord D ++ (x++a) ++ repeated (longWord D ++ (x++a)) r := by
    simp [List.append_assoc]
  rw [he]
  apply defect_return D r p (x++a) hp hD
  simpa [List.append_assoc] using period

#print axioms second_defect_return
#print axioms defect_return
#print axioms any_label_return
#print axioms longClosed
#print axioms suffixClosed
#print axioms suffix_precompose
end Defect464
