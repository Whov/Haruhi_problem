import Mathlib.Tactic
namespace Loss549

/-- Every length-P window pays one unit of loss. Taking disjoint windows
certifies the average price, with one terminal remainder. -/
theorem disjoint_windows (P : ℕ) (hP : 0<P) (xs : List ℕ)
    (hwin : ∀ pre mid post, xs=pre++mid++post → mid.length=P → 1≤mid.sum) :
    xs.length < P*(xs.sum+1) := by
  induction h : xs.length using Nat.strong_induction_on generalizing xs with
  | h k ih =>
    by_cases hk : k<P
    · have H := Nat.mul_le_mul_left P (show 1≤xs.sum+1 by omega)
      simp only [Nat.mul_one] at H
      omega
    · let a := xs.take P
      let b := xs.drop P
      have hab : a++b=xs := List.take_append_drop P xs
      have ha : a.length=P := by simp [a,List.length_take,min_eq_left (show P≤xs.length by omega)]
      have hb : b.length<k := by simp [b]; omega
      have H := ih b.length hb b (by
        intro l z r e hz
        apply hwin (a++l) z r _ hz
        simpa only [List.append_assoc,e] using hab.symm) rfl
      have ha' : 1≤a.sum := hwin [] a b (by simpa using hab.symm) ha
      have hL := congrArg List.length hab
      have hS := congrArg List.sum hab
      simp only [List.length_append, List.sum_append,ha] at hL hS
      have hn := Nat.mul_le_mul_left P (show b.sum+2≤xs.sum+1 by omega)
      calc
        k = P + b.length := by omega
        _ < P + P*(b.sum+1) := Nat.add_lt_add_left H _
        _ = P*(b.sum+2) := by ring
        _ ≤ _ := hn

/-- If cut pieces have at most C letters and nonmaximal pieces cost two
letters, one length-P window of maximal pieces is an effective obstruction. -/
theorem average (P C : ℕ) (hP : 0<P) (xs : List ℕ)
    (hC : ∀ x ∈ xs, x≤C) (hGap : ∀ x ∈ xs, x≠C → x+2≤C)
    (hRun : ∀ pre post, xs≠pre++List.replicate P C++post) :
    (xs.sum:ℚ) ≤ ((C:ℚ)-2/P)* (xs.length:ℚ)+2 := by
  let loss (x : ℕ) := if x=C then 0 else 1
  let ys := xs.map loss
  have H : ∀ l mid r, ys=l++mid++r → mid.length=P → 1≤mid.sum := by
    intro l mid r e hlen
    have e0 : xs.map loss=l++(mid++r) := by simpa [ys,List.append_assoc] using e
    obtain ⟨l',rem,ee,eL,eR⟩ := List.map_eq_append_iff.mp e0
    obtain ⟨mid',r',er,em,ep⟩ := List.map_eq_append_iff.mp eR
    by_contra hh
    have hz : ∀ x∈mid', x=C := by
      intro x hx
      by_contra hhx
      have hm : loss x∈mid := by rw [←em]; exact List.mem_map.mpr ⟨x,hx,rfl⟩
      obtain ⟨u,v,hv⟩ := List.mem_iff_append.mp hm
      rw [hv,List.sum_append,List.sum_cons] at hh
      simp [loss,hhx] at hh
    have rep (zs : List ℕ) (hh : ∀ x∈zs, x=C) : zs=List.replicate zs.length C := by
      induction zs with
      | nil => rfl
      | cons x zs ih =>
        rw [List.length_cons,List.replicate_succ,hh x (by simp),←ih (fun t ht=>hh t (by simp [ht]))]
    have heq := rep mid' hz
    have hlen' : mid'.length=P := by rw [←hlen,←em,List.length_map]
    apply hRun l' r'
    rw [ee,er,heq,hlen',List.append_assoc]
  have HQ := disjoint_windows P hP ys H
  have hfrac : ((xs.length:ℚ)/P) ≤ (ys.sum:ℚ)+1 := by
    apply (div_le_iff₀ (show (0:ℚ)<P by exact_mod_cast hP)).mpr
    simp only [ys,List.length_map] at HQ
    exact_mod_cast (Nat.le_of_lt (show xs.length < (ys.sum+1)*P by rwa [Nat.mul_comm]))
  have sum_bound (xs : List ℕ) (hC : ∀ x∈xs, x≤C) (hGap : ∀ x∈xs, x≠C → x+2≤C) :
      xs.sum+2*(xs.map loss).sum≤C*xs.length := by
    induction xs with
    | nil => simp
    | cons x rest ih =>
      have hx := hC x (by simp)
      have hx' : x+2*loss x≤C := by
        unfold loss
        split_ifs with hx0
        · simpa using hx
        · simpa using hGap x (by simp) hx0
      have hr := ih (fun u hu => hC u (by simp [hu])) (fun u hu => hGap u (by simp [hu]))
      simp only [List.sum_cons,List.map_cons,List.length_cons,Nat.mul_succ]
      omega
  have hs : xs.sum+2*ys.sum≤C*xs.length := sum_bound xs hC hGap
  have hsQ : (xs.sum:ℚ)+2*(ys.sum:ℚ)≤(C:ℚ)*xs.length := by exact_mod_cast hs
  have he : (2:ℚ)/P*(xs.length:ℚ)=2*((xs.length:ℚ)/P) := by ring
  rw [sub_mul,he]
  linarith
#print axioms disjoint_windows
#print axioms average
/-- Apply the window bound only to internal pieces. The two endpoints
may each be two longer; the whole correction still costs at most seven. -/
theorem endpoints {α : Type} (P C : ℕ) (hP : 4≤P) (hC : 1≤C)
    (xs : List α) (size : α → ℕ)
    (hRun : ∀ l r, xs.map size ≠ l++List.replicate P C++r)
    (hcap : ∀ x∈xs, size x≤C+2)
    (hinside : ∀ l r x, xs=l++x::r → l≠[] → r≠[] →
      size x=C ∨ size x+2≤C) :
    ((xs.map size).sum:ℚ) ≤ ((C:ℚ)-2/P)*(xs.length:ℚ)+7 := by
  have hpQ : (4:ℚ)≤P := by exact_mod_cast hP
  have hcQ : (1:ℚ)≤C := by exact_mod_cast hC
  have hv : (2:ℚ)/P ≤ 1/2 :=
    (div_le_iff₀ (by positivity)).mpr (by linarith)
  cases xs with
  | nil => simp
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
    have hv' : (P:ℚ)⁻¹*4≤1 := by
      rw [show (P:ℚ)⁻¹*4 = 2*(2/(P:ℚ)) by ring]
      linarith
    ring_nf at hm ⊢
    linarith
#print axioms endpoints
end Loss549
