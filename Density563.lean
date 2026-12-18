import GapProof562
import GapClip563
namespace Density563
open GapProof562

def NoInteriorMax (d : Nat) (w : List Nat) : Prop :=
  ∀ a b : Nat, (a=1 ∨ a=2) → (b=1 ∨ b=2) → ¬ [a]++E (d-1)++[b] <:+: w

theorem tails (D : Nat) (r : Runs) (a : Nat) (ha : a=1 ∨ a=2)
    (goodr : good r) (cap : ∀ k∈gaps r,k<D)
    (avoid : NoInteriorMax D (a::render r)) :
    GapClip563.tailCap (D-2) (gaps r) := by
  induction r generalizing a with
  | last k =>
    change k≤D-2+1
    have h := cap k (by simp [gaps])
    omega
  | more k b r ih =>
    obtain ⟨tail,ht⟩ := head_gaps r
    have hb := goodr.1
    have hk : k≤D-2 := by
      by_cases ne : k≤D-2
      · exact ne
      · exfalso
        have hc := cap k (by simp [gaps])
        have hkd : k=D-1 := by omega
        apply avoid a b ha hb
        exact ⟨[],render r,by simp [render,List.append_assoc,E,←hkd]⟩
    have sub : b::render r <:+: a::render (.more k b r) :=
      ⟨a::E k,[],by simp [render,E]⟩
    have q := ih b hb goodr.2 (by intro j hj;exact cap j (by simp [gaps,hj]))
      (fun a b ha hb f => avoid a b ha hb (f.trans sub))
    change GapClip563.tailCap (D-2) (k::gaps r)
    simpa only [ht,GapClip563.tailCap, hk,true_and] using q

theorem allTails (D : Nat) (r : Runs) (hh : good r)
    (cap : ∀ k∈gaps r,k<D) (avoid : NoInteriorMax D (render r)) :
    GapClip563.tailCap (D-2) (gaps r).tail := by
  cases r with
  | last => trivial
  | more k a r =>
    have sub : a::render r <:+: render (.more k a r) :=
      ⟨E k,[],by simp [E,render]⟩
    exact tails D r a hh.1 hh.2 (by intro j hj; exact cap j (by simp [gaps,hj]))
      (fun a b ha hb f => avoid a b ha hb (f.trans sub))

theorem price (D e : Nat) (hd : 2≤D) (he : 1≤e) (hle : e<D)
    (w : List Nat) (hw : ∀ t∈w,t≤2) (old : Avoid D e w)
    (avoid : NoInteriorMax D w) : 2*w.length≤(D+e-1)*score w+2*D := by
  let r := decode w
  have hr := render_decode w
  have hg := good_decode w hw
  have c := caps D e r hg (by simpa only [r,hr] using old)
  obtain ⟨tail,ht⟩ := head_gaps r
  have hhead : (gaps r).headD 0≤D-2+1 := by
    have hc := c.1 (head r) (by simp [ht])
    rw [ht]; change head r≤D-2+1; omega
  have htail := allTails D r hg c.1 (by simpa only [r,hr] using avoid)
  have p := GapClip563.paired (e-1) (D-2) (gaps r) (by omega) hhead htail c.2
  obtain ⟨hnum,hsize⟩ := tally r
  have hs := score_render r hg
  change render r=w at hr
  rw [hr] at hsize hs
  rw [hnum,Nat.add_sub_cancel,←hs] at p
  have q : D+e-1=D-2+(e-1)+2 := by omega
  rw [q,Nat.add_mul]
  omega

#print axioms price
end Density563
