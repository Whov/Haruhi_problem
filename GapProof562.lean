import Gap560
namespace GapProof562
inductive Runs where
  | last (n : Nat)
  | more (n tag : Nat) (tail : Runs)

def render : Runs → List Nat
  | .last k => List.replicate k 0
  | .more k t r => List.replicate k 0 ++ t::render r
def gaps : Runs → List Nat
  | .last k => [k]
  | .more k _ r => k::gaps r
def num : Runs → Nat
  | .last _ => 0
  | .more _ _ r => 1+num r
def head : Runs → Nat
  | .last k => k
  | .more k _ _ => k
def good : Runs → Prop
  | .last _ => True
  | .more _ t r => (t=1 ∨ t=2) ∧ good r
def bump : Runs → Runs
  | .last k => .last (k+1)
  | .more k t r => .more (k+1) t r
def decode : List Nat → Runs
  | [] => .last 0
  | t::ts => if t=0 then bump (decode ts) else .more 0 t (decode ts)
def score (w : List Nat) : Nat := (w.map fun t => if t=0 then 0 else 1).sum

theorem render_bump (r : Runs) : render (bump r) = 0 :: render r := by
  cases r <;> simp [bump,render,List.replicate_succ]
theorem render_decode (w : List Nat) : render (decode w)=w := by
  induction w with
  | nil => rfl
  | cons t ts ih =>
    by_cases h : t=0
    · subst t; simp [decode,render_bump,ih]
    · simp [decode,h,render,ih]
theorem good_bump (r : Runs) (h : good r) : good (bump r) := by
  cases r <;> exact h
theorem good_decode (w : List Nat) (h : ∀ t∈w,t≤2) : good (decode w) := by
  induction w with
  | nil => trivial
  | cons t ts ih =>
    have hr := ih fun z hz => h z (List.mem_cons_of_mem _ hz)
    by_cases hz : t=0
    · simpa only [decode,if_pos hz] using good_bump _ hr
    · rw [decode,if_neg hz]
      exact ⟨by have := h t (by simp); omega,hr⟩
theorem score_render (r : Runs) (hg : good r) : score (render r)=num r := by
  have aux (k : Nat) : score (List.replicate k 0)=0 := by simp [score]
  induction r with
  | last k => exact aux k
  | more k t r ih =>
    have ht : t≠0 := by rcases hg.1 with h|h <;> omega
    have h := ih hg.2
    simp only [render,num,score,List.map_append,List.sum_append,List.map_cons,List.sum_cons,if_neg ht]
    rw [show (List.map (fun t : Nat => if t=0 then 0 else 1) (List.replicate k 0)).sum=0 from aux k]
    change 0+(1+score (render r)) = 1+num r
    simp [h]
theorem tally (r : Runs) : (gaps r).length=num r+1 ∧ (render r).length=(gaps r).sum+num r := by
  induction r with
  | last k => simp [gaps,render,num]
  | more k t r ih =>
    simp only [gaps,render,num,List.length_cons,List.length_append,List.length_replicate,List.sum_cons]
    omega

def E (d : Nat) : List Nat := List.replicate d 0
theorem E_add (a b : Nat) : E (a+b)=E a++E b := by
  induction a with
  | zero => simp [E]
  | succ k ih => simp [E,List.replicate_succ,Nat.succ_add,←show List.replicate (k+b) 0=List.replicate k 0++List.replicate b 0 from ih]
def X (e : Nat) : List Nat := E e ++ [1] ++ E (e-1)
def Y (e : Nat) : List Nat := E (e-1) ++ [2] ++ E e
def Avoid (d e : Nat) (w : List Nat) : Prop :=
  ¬ E d <:+: w ∧ ¬ X e <:+: w ∧ ¬ Y e <:+: w

theorem avoid_factor {d e : Nat} {u w : List Nat} (h : Avoid d e w) (f : u <:+: w) :
    Avoid d e u := ⟨fun e => h.1 (e.trans f),fun e => h.2.1 (e.trans f),fun e => h.2.2 (e.trans f)⟩

theorem head_prefix (r : Runs) : ∃ rest, render r = E (head r)++rest := by
  cases r with
  | last k => exact ⟨[],by simp [render,E,head]⟩
  | more k t r => exact ⟨t::render r,rfl⟩

theorem head_gaps (r : Runs) : ∃ rest, gaps r=head r::rest := by
  cases r with
  | last => exact ⟨[],rfl⟩
  | more k t r => exact ⟨gaps r,rfl⟩

theorem cap_head (r : Runs) (d : Nat) (hc : ¬ E d <:+: render r) : head r<d := by
  by_cases hb : head r<d
  · exact hb
  · obtain ⟨rest,e⟩ := head_prefix r
    exact False.elim (hc ⟨[],E (head r-d)++rest,by
      rw [e,←List.append_assoc]
      simp only [List.nil_append,List.append_assoc,←E_add]
      rw [Nat.add_sub_of_le (by omega : d≤head r)]⟩)

theorem pair_hit (k t : Nat) (r : Runs) (a b : Nat) (ha : a≤k) (hb : b≤head r) :
    E a++[t]++E b <:+: render (.more k t r) := by
  obtain ⟨rest,e⟩ := head_prefix r
  refine ⟨E (k-a),E (head r-b)++rest,?_⟩
  change E (k-a) ++ (E a ++ [t] ++ E b) ++ (E (head r-b)++rest) =
      E k ++ t::render r
  rw [e]
  have k' : E k=E (k-a)++E a := by rw [←E_add,Nat.sub_add_cancel ha]
  have b' : E (head r)=E b++E (head r-b) := by rw [←E_add,Nat.add_sub_of_le hb]
  rw [k',b']
  simp [List.append_assoc]

theorem caps (d e : Nat) (r : Runs) (hv : good r) (ha : Avoid d e (render r)) :
    (∀ k∈gaps r,k<d) ∧ Gap560.NoDoubleHigh (e-1) (gaps r) := by
  induction r with
  | last k =>
    have hc := cap_head (.last k) d ha.1
    exact ⟨by simpa [gaps,head] using hc,trivial⟩
  | more k t r ih =>
    have hR : render r <:+: render (.more k t r) := by
      refine ⟨E k++[t],[],?_⟩
      simp [E,render,List.append_assoc]
    have rep := ih hv.2 (avoid_factor ha hR)
    obtain ⟨rest,er⟩ := head_gaps r
    have h0 : k<d := cap_head (.more k t r) d ha.1
    refine ⟨?_,?_⟩
    · intro x hx
      simp only [gaps,List.mem_cons] at hx
      rcases hx with h|h
      · rwa [h]
      · exact rep.1 x h
    · simp only [gaps,er,Gap560.NoDoubleHigh]
      refine ⟨?_,by simpa only [er] using rep.2⟩
      by_cases h1 : k≤e-1
      · exact Or.inl h1
      by_cases h2 : head r≤e-1
      · exact Or.inr h2
      exfalso
      rcases hv.1 with ht|ht
      · exact ha.2.1 (by simpa only [X,ht] using pair_hit k t r e (e-1) (by omega) (by omega))
      · exact ha.2.2 (by simpa only [Y,ht] using pair_hit k t r (e-1) e (by omega) (by omega))

theorem price (d e : Nat) (hep : 0<e) (hed : e≤d) (w : List Nat) (hw : ∀ t∈w,t≤2)
    (ha : Avoid d e w) : 2*w.length ≤ (d+e)*score w+2*(d-1) := by
  let r := decode w
  have hr : render r=w := render_decode w
  have hg := good_decode w hw
  have H := caps d e r hg (by simpa only [hr] using ha)
  have P := Gap560.paired (e-1) (d-1) (by omega) (gaps r) (fun _ hz => by have := H.1 _ hz; omega) H.2
  obtain ⟨a,b⟩ := tally r
  have eu := score_render r hg
  rw [hr] at b eu
  by_cases hz : d=0
  · subst d
    exact False.elim (ha.1 ⟨[],w,by simp [E]⟩)
  have HH : (d-1)+(e-1)+2=d+e := by omega
  rw [eu,←HH,Nat.add_mul] 
  rw [a] at P
  simp only [Nat.add_sub_cancel] at P
  omega

#print axioms price
end GapProof562
