import Action513
namespace Words513
open Action513 Index513 Defect464 FixedHeld447 PeriodTable464

def Models (D : Nat) (w : List Nat) (e : Equiv.Perm (Fin (D+1))) : Prop :=
  ∀ p : Fin (D+1) → Nat, walk (List.ofFn p) w = applyP p e

theorem nil (D : Nat) : Models D [] 1 := by intro p; rfl

theorem append {D : Nat} {a b : List Nat} {ea eb : Equiv.Perm (Fin (D+1))}
    (ha : Models D a ea) (hb : Models D b eb) : Models D (a++b) (ea*eb) := by
  intro p
  rw [walk_app,ha,applyP,hb]
  rfl

theorem zero (D : Nat) (hD : 4≤D) : Models D [0] (Z D) :=
  fun p => adv0 D hD p

theorem two (D : Nat) (hD : 4≤D) : Models D [2] ((R D)⁻¹*(R D)⁻¹*Z D) :=
  fun p => adv2 D hD p

theorem zeros_model (D m : Nat) (hD : 4≤D) : Models D (List.replicate m 0) ((Z D)^m) := by
  induction m with
  | zero => simpa using nil D
  | succ m ih =>
    rw [show List.replicate (m+1) (0:Nat)=[0]++List.replicate m 0 by rw [List.replicate_succ]; rfl,
      pow_succ']
    exact append (zero D hD) ih

theorem rep {D : Nat} {w : List Nat} {e : Equiv.Perm (Fin (D+1))}
    (h : Models D w e) (m : Nat) : Models D (repeated w m) (e^m) := by
  induction m with
  | zero => simpa [repeated] using nil D
  | succ m ih =>
    rw [repeated_succ,pow_succ']
    exact append h ih

theorem ofFn_val (D : Nat) : List.ofFn (fun i : Fin (D+1) => i.val) = List.range (D+1) := by
  apply List.ext_getElem (by simp)
  intro i hi hj
  simp only [List.getElem_ofFn,List.getElem_range]

theorem model_return {D : Nat} {w : List Nat} {e : Equiv.Perm (Fin (D+1))}
    (hm : Models D w e) (hr : walk (List.range (D+1)) w=List.range (D+1)) : e=1 := by
  have he := hm (fun i => i.val)
  rw [ofFn_val,hr,← ofFn_val] at he
  apply Equiv.ext
  intro i
  apply Fin.ext
  have hh := congrArg (fun t : List Nat => t[i.val]?) he
  change (List.ofFn (fun j : Fin (D+1) => j.val))[i.val]? =
    (List.ofFn (fun j : Fin (D+1) => (e j).val))[i.val]? at hh
  have h1 : i.val < (List.ofFn (fun j : Fin (D+1) => j.val)).length := by
    rw [List.length_ofFn]; exact i.isLt
  have h2 : i.val < (List.ofFn (fun j : Fin (D+1) => (e j).val)).length := by
    rw [List.length_ofFn]; exact i.isLt
  rw [List.getElem?_eq_getElem h1,List.getElem?_eq_getElem h2] at hh
  simp only [List.getElem_ofFn,Option.some.injEq] at hh
  exact hh.symm

theorem pow_near {G : Type*} [Group G] (f : G) (n k : Nat)
    (hk : k≤n) (h : f^n=1) : f^(n-k)=(f^k)⁻¹ := by
  calc
    f^(n-k) = (f^(n-k)*f^k)*(f^k)⁻¹ := by group
    _ = (f^k)⁻¹ := by rw [←pow_add,Nat.sub_add_cancel hk,h,one_mul]

theorem z_period (D : Nat) (hD : 4≤D) : (Z D)^D=1 := by
  apply model_return (zeros_model D D hD)
  rw [← ofFn_val, List.ofFn_succ' (fun i : Fin (D+1) => i.val), List.concat_eq_append, Defect464.zeros]
  have h := List.rotate_length (List.ofFn (fun i : Fin D => i.castSucc.val))
  rw [List.length_ofFn] at h
  rw [h]

theorem z_near (D : Nat) (hD : 4≤D) : (Z D)^(D-3)=(Z D)⁻¹*(Z D)⁻¹*(Z D)⁻¹ := by
  rw [pow_near _ D 3 (by omega) (z_period D hD)]
  simp [pow_succ,mul_inv_rev,mul_assoc]

theorem short_model (D : Nat) (hD : 4≤D) : Models D (shortWord D) (CropGroup512.s (Z D) (R D)) := by
  unfold shortWord
  have hh := append (zeros_model D (D-3) hD) (two D hD)
  rw [z_near D hD] at hh
  simpa [CropGroup512.s,mul_assoc] using hh

theorem long_model (D : Nat) (hD : 4≤D) : Models D (longWord D) (CropGroup512.l (Z D) (R D)) := by
  rw [show longWord D = [0] ++ shortWord D by
    unfold longWord shortWord
    rw [show D-2=(D-3)+1 by omega,List.replicate_succ]
    rfl]
  exact append (zero D hD) (short_model D hD)

theorem suffix_model (D : Nat) (hD : 4≤D) : Models D (suffixWord D) (CropGroup512.u (Z D) (R D)) := by
  have hh := append (two D hD) (short_model D hD)
  simpa [suffixWord,CropGroup512.u,CropGroup512.l,mul_assoc] using hh

#print axioms model_return
#print axioms long_model
end Words513
