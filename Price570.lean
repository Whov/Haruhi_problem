import Std
namespace Price570

/-- The streak counter (q) is immediately before the first item. -/
def HasCap (A B : Nat) : Nat → List Nat → Prop
  | _, [] => True
  | q, x::xs =>
      if x=A then q+1<B ∧ HasCap A B (q+1) xs
      else x<A ∧ HasCap A B 0 xs

theorem charge (A B q : Nat) (xs : List Nat) (hq : q<B)
    (h : HasCap A B q xs) :
    B*xs.sum+xs.length+q ≤ (B*A)*xs.length+B-1 := by
  induction xs generalizing q with
  | nil => simp; omega
  | cons x xs ih =>
    by_cases hx : x=A
    · have ht : q+1<B ∧ HasCap A B (q+1) xs := by simpa [HasCap,hx] using h
      have hi := ih (q+1) ht.1 ht.2
      subst x
      simp only [List.sum_cons,List.length_cons,Nat.mul_add,Nat.mul_one]
      omega
    · have ht : x<A ∧ HasCap A B 0 xs := by simpa [HasCap,hx] using h
      have hi := ih 0 (by omega) ht.2
      have le : B*(x+1) ≤ B*A := Nat.mul_le_mul_left B (by omega)
      rw [Nat.mul_add,Nat.mul_one] at le
      simp only [List.sum_cons,List.length_cons,Nat.mul_add,Nat.mul_one]
      omega

def NR : List Bool → Prop
  | [] => True
  | [_] => True
  | a::b::bs => (a=false ∨ b=true) ∧ NR (b::bs)

theorem true_tail (w : List Bool) (ht : NR (true::w)) :
    w = List.replicate w.length true := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    have h : a=true ∧ NR (a::w) := by simpa [NR] using ht
    obtain ⟨rfl,h⟩ := h
    simp only [List.length_cons,List.replicate_succ,List.cons.injEq,true_and]
    exact ih h

theorem two_blocks (w : List Bool) (ht : NR w) :
    ∃ a b : Nat, w=List.replicate a false ++ List.replicate b true := by
  induction w with
  | nil => exact ⟨0,0,rfl⟩
  | cons z w ih =>
    cases z
    · have h : NR w := by cases w <;> simp_all [NR]
      obtain ⟨a,b,he⟩ := ih h
      exact ⟨a+1,b, by simpa only [List.replicate_succ,List.cons_append] using congrArg (false::·) he⟩
    · exact ⟨0,w.length+1,by simp only [List.replicate_zero,List.nil_append,List.replicate_succ,
        List.cons.injEq,true_and]; exact true_tail w ht⟩

theorem rep_add {α : Type} (x : α) (a b : Nat) :
    List.replicate (a+b) x = List.replicate a x ++ List.replicate b x := by
  induction a with
  | zero => simp
  | succ a ih => rw [Nat.succ_add,List.replicate_succ,ih,List.replicate_succ,List.cons_append]

theorem long_orient (R : Nat) (w : List Bool) (ht : NR w) (len : 2*R+1≤w.length) :
    (List.replicate (R+1) false <:+: w) ∨ (List.replicate (R+1) true <:+: w) := by
  obtain ⟨a,b,rfl⟩ := two_blocks w ht
  simp only [List.length_append,List.length_replicate] at len
  by_cases h : R+1≤a
  · have ha : a=(R+1)+(a-(R+1)) := by omega
    rw [show List.replicate a false = List.replicate (R+1) false ++ List.replicate (a-(R+1)) false by rw [←rep_add,←ha],List.append_assoc]
    exact Or.inl ⟨[],_,rfl⟩
  · have hb : b=(R+1)+(b-(R+1)) := by omega
    rw [show List.replicate b true = List.replicate (R+1) true ++ List.replicate (b-(R+1)) true by rw [←rep_add,←hb],←List.append_assoc]
    exact Or.inr ⟨_,_,rfl⟩

#print axioms charge
#print axioms long_orient

theorem packed_price (A B M m d δ : Nat) (hb : 0<B)
    (p : 2*m+2*δ≤(A+2)*d+2*M+4)
    (q : d≤2*B*δ+2*B+2) :
    2*B*m ≤ (B*(A+2)-1)*d+(2*M+8)*B := by
  have e := Nat.mul_le_mul_left B p
  simp only [Nat.mul_add] at e
  have h : 0<B*(A+2) := Nat.mul_pos hb (by omega)
  have hd : (B*(A+2)-1)*d+d=B*((A+2)*d) := by
    calc
      _ = (B*(A+2)-1+1)*d := by rw [Nat.add_mul,Nat.one_mul]
      _ = _ := by rw [show B*(A+2)-1+1=B*(A+2) by omega,Nat.mul_assoc]
  have cm (v : Nat) : B*(2*v)=2*B*v := by rw [←Nat.mul_assoc,Nat.mul_comm B 2]
  rw [cm m,cm δ] at e
  rw [Nat.add_mul,Nat.mul_comm (2*M) B]
  omega

#print axioms packed_price

def pairs : List Nat → List Nat
  | x::y::g => (x+y)::pairs g
  | _ => []

theorem balance (g : List Nat) (M : Nat) (bound : ∀ x∈g, x≤M) :
    (g.length=2*(pairs g).length ∧ g.sum=(pairs g).sum) ∨
    (g.length=2*(pairs g).length+1 ∧ g.sum≤(pairs g).sum+M) := by
  match g with
  | [] => exact Or.inl ⟨rfl,rfl⟩
  | [x] => exact Or.inr ⟨rfl,by simpa [pairs] using bound x (by simp)⟩
  | x::y::g =>
    have h := balance g M (fun z hz => bound z (by simp [hz]))
    simp only [List.length_cons,List.sum_cons,pairs]
    rcases h with ⟨h1,h2⟩|⟨h1,h2⟩
    · exact Or.inl ⟨by omega,by omega⟩
    · exact Or.inr ⟨by omega,by omega⟩
termination_by g.length

theorem sumCap (A : Nat) (ps : List Nat) (hc : ∀ k∈ps,k≤A) :
    ps.sum≤A*ps.length := by
  induction ps with
  | nil => simp
  | cons k ks ih =>
    have h := hc k (by simp)
    have i := ih (fun x hx => hc x (by simp [hx]))
    simp only [List.length_cons,List.sum_cons,Nat.mul_add,Nat.mul_one]
    omega

theorem packed_gap_price (A B M m d : Nat) (g pre mid post : List Nat)
    (hb : 0<B) (am : A≤2*M) (n : g.length=d+1)
    (hm : m≤g.sum+d+2)
    (split : pairs g=pre++mid++post) (endpoints : pre.length+post.length≤2)
    (gcap : ∀ x∈g,x≤M) (pcap : ∀ x∈pairs g,x≤A)
    (runs : HasCap A B 0 mid) :
    2*B*m ≤ (B*(A+2)-1)*d+(2*M+8)*B := by
  let j := (pairs g).length
  let δ := A*j-(pairs g).sum
  have hs : (pairs g).sum≤A*j := sumCap A (pairs g) pcap
  have de : δ+(pairs g).sum=A*j := by unfold δ;omega
  have Cpre := sumCap A pre (fun x hx => pcap x (by rw [split]; simp [hx]))
  have Cpost := sumCap A post (fun x hx => pcap x (by rw [split]; simp [hx]))
  have Ch := charge A B 0 mid hb runs
  have LB : j=pre.length+mid.length+post.length := by dsimp [j];rw [split];simp only [List.length_append]
  have SB : (pairs g).sum=pre.sum+mid.sum+post.sum := by rw [split];simp only [List.sum_append]
  have BB : j≤B*δ+B+1 := by
    have aa := congrArg (B*·) de
    have bb := congrArg (A*·) LB
    have hp := Nat.mul_le_mul_left B Cpre
    have hz := Nat.mul_le_mul_left B Cpost
    rw [SB] at aa
    simp only [Nat.mul_add] at aa bb
    rw [bb] at aa
    simp only [Nat.mul_add,←Nat.mul_assoc] at aa hp hz
    omega
  have H := balance g M gcap
  apply packed_price _ _ _ _ _ δ hb
  · rcases H with ⟨hg,hsum⟩|⟨hg,hsum⟩
    · change g.length = 2*j at hg
      have eq : A*d+A=2*(A*j) := by
        have h := congrArg (A*·) (show d+1=2*j by omega)
        rw [Nat.mul_add,Nat.mul_one,←Nat.mul_assoc,Nat.mul_comm A 2,Nat.mul_assoc] at h
        exact h
      simp only [Nat.add_mul,Nat.mul_comm 2 d]
      omega
    · change g.length=2*j+1 at hg
      have eq : A*d=2*(A*j) := by
        have h := congrArg (A*·) (show d=2*j by omega)
        rw [←Nat.mul_assoc,Nat.mul_comm A 2,Nat.mul_assoc] at h
        exact h
      simp only [Nat.add_mul,Nat.mul_comm 2 d]
      omega
  · have hg : d≤2*j := by
      rcases H with ⟨hg,_⟩|⟨hg,_⟩
      · change g.length=2*j at hg; omega
      · change g.length=2*j+1 at hg; omega
    rw [Nat.mul_assoc]
    omega

#print axioms packed_gap_price

theorem cap_of_no_streak (A B q : Nat) (xs : List Nat) (hq : q<B)
    (hc : ∀ x∈xs, x≤A) (ht : ¬ List.replicate B A <:+: List.replicate q A ++ xs) :
    HasCap A B q xs := by
  induction xs generalizing q with
  | nil => trivial
  | cons x xs ih =>
    have hcap := hc x (by simp)
    have hc' : ∀ y∈xs, y≤A := fun y hy => hc y (by simp [hy])
    by_cases he : x=A
    · subst x
      have hx : List.replicate q A ++ A::xs = List.replicate (q+1) A ++ xs := by
        rw [rep_add,List.append_assoc]
        rfl
      rw [hx] at ht
      have hr : q+1<B := by
        by_cases hh : q+1<B
        · exact hh
        exfalso
        have eq : q+1=B := by omega
        rw [eq] at ht
        exact ht ⟨[],xs,rfl⟩
      simpa [HasCap] using And.intro hr (ih (q+1) hr hc' ht)
    · have inf : xs <:+: List.replicate q A ++ x::xs :=
        ⟨List.replicate q A++[x],[],by simp [List.append_assoc]⟩
      simp only [HasCap,he,if_false]
      exact ⟨by omega,ih 0 (by omega) hc' (fun e => ht (e.trans inf))⟩

#print axioms cap_of_no_streak
end Price570
