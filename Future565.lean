import Controls509
namespace Future565
open Ledger465 Priced478 Spacing468 Chain472 Spine473 PeriodTable464 Defect464 CropTable465
open MaxRun479
set_option maxHeartbeats 5000000

def mark3 (p : Option Rec) (x y : Rec) : Bool := mark p x || heavyDef y

def priced3 (R : Nat) (p : Option Rec) : List Rec → List (Price × Nat)
  | [] | [_] => []
  | x::y::ys => (classify R (mark3 p x y) (width x),width x) :: priced3 R (some x) (y::ys)

def flags3 (R : Nat) (p : Option Rec) (xs : List Rec) :=
  ((priced3 R p xs).map Prod.fst).map Price.breakRun

def Valid3 (R : Nat) (p : Option Rec) (xs : List Rec) :=
  ∀ k j, (k,j) ∈ priced3 R p xs → j+k.save ≤ R+k.extra

theorem validTail {R : Nat} {p : Option Rec} {x y : Rec} {ys : List Rec}
    (h : Valid3 R p (x::y::ys)) : Valid3 R (some x) (y::ys) := by
  intro k j hj
  exact h k j (by simp [priced3,hj])

theorem local3 (R : Nat) (p : Option Rec) (xs : List Rec)
    (hall : ∀ x ∈ xs, width x ≤ R+1)
    (hadj : TightList R xs)
    (hprev : ∀ a b tail, p=some a → xs=b::tail → Tight R a b) :
    Valid3 R p xs := by
  cases xs with
  | nil => intro k j h; simp [priced3] at h
  | cons x xs =>
    cases xs with
    | nil => intro k j h; simp [priced3] at h
    | cons y ys =>
      intro k j hj
      simp only [priced3,List.mem_cons] at hj
      rcases hj with hj|hj
      · cases hj
        refine classify_local R _ _ (hall x (by simp)) ?_
        intro hu
        have hw : mark p x=false := by
          have h : mark p x=false ∧ heavyDef y=false := by simpa [mark3] using hu
          exact h.1
        cases p with
        | none => simp [mark] at hw
        | some a =>
          simp [mark,heavyDef] at hw
          exact hprev a x (y::ys) rfl rfl hw.1 hw.2
      · refine local3 R (some x) (y::ys) (fun a ha => hall a (by simp [ha])) ?_ ?_ k j hj
        · intro a b pre post he
          apply hadj a b (x::pre) post
          simp only [List.cons_append]
          rw [←he]
        · intro a b tail e1 e2
          cases e1
          cases e2
          exact hadj x y [] ys rfl
termination_by xs.length

theorem masks3 (R : Nat) (p : Option Rec) (xs : List Rec) :
    (priced3 R p xs).map (fun z => z.1.extra) =
      (masks ((p.map heavyDef).getD true) (xs.map heavyDef)).map bit := by
  cases xs with
  | nil => rfl
  | cons x xs =>
    cases xs with
    | nil => rfl
    | cons y ys =>
      simpa only [priced3,masks,List.map_cons,classify_extra,mark3,mark,Option.map_some,Option.getD_some] using
        congrArg (List.cons (bit (mark3 p x y))) (masks3 R (some x) (y::ys))
termination_by xs.length

theorem extra3 (R : Nat) (xs : List Rec) :
    ((priced3 R none xs).map fun z => z.1.extra).sum ≤ 3*heavy (xs.map heavyDef)+2 := by
  have H (bs : List Bool) : (bs.map bit).sum=heavy bs := by
    induction bs <;> simp_all [heavy]
  rw [masks3,H]
  cases xs with
  | nil => simp [masks,heavy]
  | cons x xs =>
    have hh := mark_head true (heavyDef x) (xs.map heavyDef)
    simp only [Option.map_none,Option.getD_none,List.map_cons,heavy] at *
    have hbit : bit true=1 := rfl
    omega

theorem lengths3 (R : Nat) (p : Option Rec) (xs : List Rec) :
    (priced3 R p xs).length = xs.length-1 ∧
    ((priced3 R p xs).map Prod.snd).sum = (xs.dropLast.map width).sum := by
  cases xs with
  | nil => exact ⟨rfl,rfl⟩
  | cons x xs =>
    cases xs with
    | nil => exact ⟨rfl,rfl⟩
    | cons y ys =>
      obtain ⟨h1,h2⟩ := lengths3 R (some x) (y::ys)
      simp only [priced3,List.length_cons,List.map_cons,List.sum_cons, List.dropLast_cons_cons] at *
      omega
termination_by xs.length

theorem head3 (R : Nat) (p : Option Rec) (x y : Rec)
    (h : (classify R (mark3 p x y) (width x)).breakRun=false)
    (hl : width x+(classify R (mark3 p x y) (width x)).save≤
      R+(classify R (mark3 p x y) (width x)).extra) :
    (loss x=1 ∧ width x=R) ∧ loss y=1 := by
  have hm : mark3 p x y=false := by
    cases e : mark3 p x y
    · rfl
    · simp [classify,e,Price.breakRun] at h
  have H : mark p x=false ∧ heavyDef y=false := by simpa [mark3] using hm
  have hx := head_false R p x (by simpa only [H.1,hm] using h) (by simpa only [H.1,hm] using hl)
  refine ⟨hx,?_⟩
  simpa [heavyDef] using H.2

theorem prefix3 (R k : Nat) (p : Option Rec) (xs : List Rec) (hk : 0<k)
    (hv : Valid3 R p xs)
    (hf : List.replicate k false <+: flags3 R p xs) :
    ∃ mid y rest, xs = mid ++ y::rest ∧ mid.length=k ∧
      (∀ x∈mid,loss x=1 ∧ width x=R) ∧ loss y=1 := by
  induction k generalizing p xs with
  | zero => omega
  | succ k ih =>
    cases xs with
    | nil => simp [flags3,priced3,List.replicate_succ] at hf
    | cons x xs =>
      cases xs with
      | nil => simp [flags3,priced3,List.replicate_succ] at hf
      | cons y ys =>
        obtain ⟨t,ht⟩ := hf
        change false :: (List.replicate k false ++ t) =
          (classify R (mark3 p x y) (width x)).breakRun :: flags3 R (some x) (y::ys) at ht
        have H := List.cons.inj ht
        obtain ⟨hx,hy⟩ := head3 R p x y H.1.symm (hv _ _ (by simp [priced3]))
        by_cases hk : k=0
        · subst k
          exact ⟨[x],y,ys,rfl,rfl,by simpa using hx,hy⟩
        · obtain ⟨mid,j,tail,he,hm,hq,hj⟩ := ih (some x) (y::ys) (by omega) (validTail hv) ⟨t,H.2⟩
          refine ⟨x::mid,j,tail,by simp [he],by simp [hm],?_,hj⟩
          intro z hz
          rcases List.mem_cons.mp hz with rfl|hz
          · exact hx
          · exact hq z hz

theorem infix3 (R k : Nat) (p : Option Rec) (xs : List Rec) (hk : 0<k)
    (hv : Valid3 R p xs) (hf : List.replicate k false <:+: flags3 R p xs) :
    ∃ pre mid y rest, xs=pre++mid++y::rest ∧ mid.length=k ∧
      (∀ x∈mid,loss x=1 ∧ width x=R) ∧ loss y=1 := by
  obtain ⟨a,b,hb⟩ := hf
  induction a generalizing p xs with
  | nil =>
    obtain ⟨mid,y,rest,he,hm,hg,hy⟩ := prefix3 R k p xs hk hv ⟨b,by simpa using hb⟩
    exact ⟨[],mid,y,rest,by simpa using he,hm,hg,hy⟩
  | cons c a ih =>
    cases xs with
    | nil => simp [flags3,priced3] at hb
    | cons x xs =>
      cases xs with
      | nil => simp [flags3,priced3] at hb
      | cons y ys =>
        change c::(a++List.replicate k false++b) =
          (classify R (mark3 p x y) (width x)).breakRun :: flags3 R (some x) (y::ys) at hb
        obtain ⟨pre,mid,z,rest,he,hm,hg,hz⟩ := ih (some x) (y::ys) (validTail hv) (List.cons.inj hb).2
        exact ⟨x::pre,mid,z,rest,by simp [he],hm,hg,hz⟩


theorem ends0 (g : Nat) (hg : 4≤g) (cs : List Pack474.C)
    (hgood : ∀ c∈cs, Pack474.good g c) (j : Nat) (rest : List Rec)
    (hrest : ∀ y∈rest, y∈(split cs).2) :
    ∃ t, repeated (E g) j ++ materialize g Prod.fst rest ++ [0]=0::t := by
  cases j with
  | zero =>
    cases rest with
    | nil => exact ⟨[],rfl⟩
    | cons y ys =>
      have hy := hrest y (by simp)
      obtain ⟨t,ht⟩ := (hgood (.defect y.1) (Caps476.record_member hy)).1
      refine ⟨t ++ repeated (E g) y.2 ++ materialize g Prod.fst ys ++ [0],?_⟩
      simp [materialize,atom,ht,repeated,List.append_assoc,List.cons_append]
  | succ j =>
    obtain ⟨t,ht⟩ := Caps476.max_zero g hg
    refine ⟨t ++ repeated (E g) j ++ materialize g Prod.fst rest ++ [0],?_⟩
    simp [repeated_succ,ht,List.append_assoc,List.cons_append]

theorem noMax3 (g R m lead : Nat) (hg : 4≤g) (hR : 2≤R) (hm : 0<m)
    (cs : List Pack474.C) (raw : List Nat)
    (hgood : ∀ c∈cs, Pack474.good g c)
    (hv : Valid3 R none (split cs).2)
    (hf : (repeated (E g) lead ++ materialize g Prod.fst (split cs).2 ++ [0]) <:+: raw)
    (hc : ∀ z ds, (rawDefect g z ++ encode g (R+1) ds ++ [0]) <:+: raw → ds.length<m) :
    ¬ List.replicate m false <:+: flags3 R none (split cs).2 := by
  intro bad
  obtain ⟨a,mid,y,rest,hs,hlen,hmid,hy⟩ := infix3 R m none (split cs).2 hm hv bad
  obtain ⟨ds,hds⟩ := lift_chain g R cs mid hgood (fun x hx => by rw [hs]; simp [hx]) hmid
  have Hlength : ds.length=m := by rwa [hds,List.length_map] at hlen
  obtain ⟨⟨w,c⟩,j⟩ := y
  change c=1 at hy
  subst c
  have hws : ((w,1),j) ∈ (split cs).2 := by rw [hs];simp
  have hval := (hgood (.defect (w,1)) (Caps476.record_member hws)).2.2 rfl
  have H : ∃ t : Defect, w=rawDefect g t := by
    rcases hval with h|h
    · exact ⟨.X,h⟩
    · exact ⟨.Y,h⟩
  obtain ⟨z,hw⟩ := H
  cases ds with
  | nil => simp at Hlength; omega
  | cons u us =>
    have hlen' : (us++[z]).length=m := by simp at Hlength ⊢; exact Hlength
    have hrest : ∀ x∈rest, x∈(split cs).2 := by intro x hx; rw [hs]; simp [hx]
    obtain ⟨post,hpost⟩ := ends0 g hg cs hgood j rest hrest
    have cut : (rawDefect g u ++ encode g (R+1) (us++[z]) ++ [0]) <:+: raw := by
      apply List.IsInfix.trans _ hf
      refine ⟨repeated (E g) lead ++ materialize g Prod.fst a,post,?_⟩
      rw [hs,hds]
      simp only [materialize,List.flatMap_append] at hpost ⊢
      rw [show ((u::us).map (record g (R+1))).flatMap (atom g Prod.fst) =
        rawDefect g u ++ encode g (R+1) us ++ repeated (E g) (R+1-2)
        from render_chain g (R+1) u us]
      simp only [List.flatMap_cons,atom,Prod.fst,Prod.snd,hw,encode_append,encode_cons,
        show encode g (R+1) [] = [] from rfl,CropTable465.gapWord,List.nil_append,List.append_nil,
        List.append_assoc]
      simp only [List.append_assoc] at hpost
      rw [hpost]
      simp
    have h := hc u (us++[z]) cut
    omega

#print axioms noMax3
end Future565
