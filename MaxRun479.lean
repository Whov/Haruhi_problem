import Priced478
namespace MaxRun479
open Ledger465 Priced478 Spacing468 Chain472 Spine473 PeriodTable464 Defect464 CropTable465
set_option maxHeartbeats 2000000

def flags (R : Nat) (p : Option Rec) (xs : List Rec) :=
  ((priced R p xs).map Prod.fst).map Price.breakRun

theorem head_false (R : Nat) (p : Option Rec) (x : Rec)
    (h : (classify R (mark p x) (width x)).breakRun = false)
    (hl : width x+(classify R (mark p x) (width x)).save ≤
      R+(classify R (mark p x) (width x)).extra) :
    loss x = 1 ∧ width x = R := by
  by_cases hm : mark p x
  · simp [classify,hm,Price.breakRun] at h
  by_cases hw : width x < R
  · simp [classify,hm,hw,Price.breakRun] at h
  have hh : mark p x = false := Bool.eq_false_iff.mpr hm
  have hx : loss x = 1 := by
    simp [mark,heavyDef] at hh
    exact hh.2
  simp [classify,hm,hw,Price.save,Price.extra] at hl
  exact ⟨hx,by omega⟩

def Valid (R : Nat) (p : Option Rec) (xs : List Rec) :=
  ∀ k j, (k,j) ∈ priced R p xs → j+k.save ≤ R+k.extra

theorem valid_tail {R : Nat} {p : Option Rec} {x y : Rec} {ys : List Rec}
    (h : Valid R p (x::y::ys)) : Valid R (some x) (y::ys) := by
  intro k j hj
  exact h k j (by simp [priced,hj])

theorem prefix_run (R k : Nat) (p : Option Rec) (xs : List Rec)
    (hv : Valid R p xs)
    (hf : List.replicate k false <+: flags R p xs) :
    ∃ mid rest, xs = mid ++ rest ∧ mid.length = k ∧
      ∀ x ∈ mid, loss x = 1 ∧ width x = R := by
  induction k generalizing p xs with
  | zero => exact ⟨[],xs,rfl,rfl,by simp⟩
  | succ k ih =>
    cases xs with
    | nil => simp [flags,priced,List.replicate_succ] at hf
    | cons x xs =>
      cases xs with
      | nil => simp [flags,priced,List.replicate_succ] at hf
      | cons y ys =>
        obtain ⟨t,ht⟩ := hf
        change false :: (List.replicate k false ++ t) =
          (classify R (mark p x) (width x)).breakRun :: flags R (some x) (y::ys) at ht
        have hh := List.cons.inj ht
        obtain ⟨mid,rest,he,hk,hm⟩ :=
          ih (some x) (y::ys) (valid_tail hv) ⟨t,hh.2⟩
        have hx := head_false R p x hh.1.symm
          (hv _ _ (by simp [priced]))
        exact ⟨x::mid,rest,by simp [he],by simp [hk],by intro z hz; rcases List.mem_cons.mp hz with rfl|hz; exacts [hx,hm z hz]⟩

theorem infix_run (R k : Nat) (p : Option Rec) (xs : List Rec)
    (hv : Valid R p xs)
    (hf : List.replicate k false <:+: flags R p xs) :
    ∃ pre mid rest, xs = pre ++ mid ++ rest ∧ mid.length = k ∧
      ∀ x ∈ mid, loss x = 1 ∧ width x = R := by
  obtain ⟨a,b,hb⟩ := hf
  induction a generalizing p xs with
  | nil =>
    have hh : List.replicate k false <+: flags R p xs := ⟨b,by simpa using hb⟩
    obtain ⟨mid,rest,he,hk,hm⟩ := prefix_run R k p xs hv hh
    exact ⟨[],mid,rest,by simpa using he,hk,hm⟩
  | cons c a ih =>
    cases xs with
    | nil => simp [flags,priced] at hb
    | cons x xs =>
      cases xs with
      | nil => simp [flags,priced] at hb
      | cons y ys =>
        change c :: (a ++ List.replicate k false ++ b) =
          (classify R (mark p x) (width x)).breakRun :: flags R (some x) (y::ys) at hb
        obtain ⟨pre,mid,rest,he,hk,hm⟩ :=
          ih (some x) (y::ys) (valid_tail hv) (List.cons.inj hb).2
        exact ⟨x::pre,mid,rest,by simp [he],hk,hm⟩

#print axioms infix_run

def record (g r : Nat) (z : Defect) : Rec := ((rawDefect g z,1),r-2)

theorem render_chain (g r : Nat) (z : Defect) (ds : List Defect) :
    materialize g Prod.fst ((z::ds).map (record g r)) =
    rawDefect g z ++ encode g r ds ++ repeated (E g) (r-2) := by
  induction ds generalizing z with
  | nil => simp [materialize,atom,record,encode]
  | cons x xs ih =>
    change atom g Prod.fst (record g r z) ++
        materialize g Prod.fst ((x::xs).map (record g r)) = _
    rw [ih,encode_cons]
    simp [atom,record,CropTable465.gapWord,List.append_assoc]

theorem lift_chain (g R : Nat) (cs : List Pack474.C) (mid : List Rec)
    (hgood : ∀ c ∈ cs, Pack474.good g c)
    (hs : ∀ x ∈ mid, x ∈ (split cs).2)
    (hm : ∀ x ∈ mid, loss x=1 ∧ width x=R) :
    ∃ ds : List Ledger465.Defect, mid = ds.map (record g (R+1)) := by
  induction mid with
  | nil => exact ⟨[],rfl⟩
  | cons x xs ih =>
    obtain ⟨⟨w,d⟩,j⟩ := x
    have hx : ((w,d),j) ∈ (split cs).2 := hs _ (by simp)
    obtain ⟨hd,hj⟩ := hm ((w,d),j) (by simp)
    change d=1 at hd
    change j+1=R at hj
    subst d
    have hrei : j=R+1-2 := by omega
    have hw := (hgood (.defect (w,1)) (Caps476.record_member hx)).2.2 rfl
    obtain ⟨ds,he⟩ := ih (fun t ht => hs t (by simp [ht])) (fun t ht => hm t (by simp [ht]))
    rcases hw with h|h <;> subst w
    · exact ⟨.X::ds,by simp [he,hrei,record,rawDefect]⟩
    · exact ⟨.Y::ds,by simp [he,hrei,record,rawDefect]⟩

theorem no_max_run (g R m lead : Nat) (hg : 4≤g) (hR : 2≤R)
    (cs : List Pack474.C) (raw : List Nat)
    (hgood : ∀ c ∈ cs, Pack474.good g c)
    (hv : Valid R none (split cs).2)
    (hf : (repeated (E g) lead ++ materialize g Prod.fst (split cs).2 ++ [0]) <:+: raw)
    (hc : ∀ z ds, (rawDefect g z ++ encode g (R+1) ds ++ [0]) <:+: raw → ds.length < m) :
    ¬ List.replicate (m+1) false <:+: flags R none (split cs).2 := by
  intro hfmax
  obtain ⟨a,mid,b,hs,hm,ht⟩ := infix_run R (m+1) none (split cs).2 hv hfmax
  obtain ⟨ds,hds⟩ := lift_chain g R cs mid hgood (fun x hx => by rw [hs]; simp [hx]) ht
  cases ds with
  | nil => simp [hds] at hm
  | cons z ds =>
    have hl : ds.length=m := by simpa [hds] using hm
    obtain ⟨t,ht⟩ := Caps476.max_zero g hg
    have hz : ∃ u, repeated (E g) (R+1-2) = 0::u := by
      have k : R+1-2=(R-2)+1 := by omega
      rw [k,repeated_succ,ht]
      exact ⟨_,rfl⟩
    obtain ⟨u,hu⟩ := hz
    have hc' : (rawDefect g z ++ encode g (R+1) ds ++ [0]) <:+: raw := by
      apply List.IsInfix.trans _ hf
      refine ⟨repeated (E g) lead ++ materialize g Prod.fst a,
        u ++ materialize g Prod.fst b ++ [0],?_⟩
      rw [hs,hds]
      simp only [materialize,List.flatMap_append]
      change _ = repeated (E g) lead ++
        (materialize g Prod.fst a ++ materialize g Prod.fst ((z::ds).map (record g (R+1))) ++
          materialize g Prod.fst b) ++ [0]
      rw [render_chain,hu]
      simp [List.append_assoc,List.cons_append,materialize]
    have hh := hc z ds hc'
    omega

#print axioms no_max_run
theorem legal5 {α : Type} (held : α) {p : List α} {raw : List Nat}
    (hp : p.length=16) (hn : (Join471.Trace471.rows held p raw).Nodup)
    (cs : List Pack474.C) (hgood : ∀ c ∈ cs, Pack474.good 5 c)
    (hf : (repeated (E 5) (split cs).1 ++ materialize 5 Prod.fst (split cs).2 ++ [0]) <:+: raw) :
    legal 70 70 (flags 29 none (split cs).2) := by
  have hz := Join471.Trace471.noRepeat_of_trace held p raw hn
  have hcap := (Caps476.cell_caps 5 (29+1) (by decide) raw
    (Literal470.pure5 hp hz (by decide : 0≤2)) cs hgood hf).2
  have ht := Local477.cell_adjacent 5 (29+1) (by decide) raw
    (Literal470.no_Y_overlong5 hp hz) (Join471.no_longX_after5 held hp hn) cs hgood hf
  exact legal_maximal 70 _ (no_max_run 5 29 70 _ (by decide) (by decide)
    cs raw hgood (from_cells 5 29 cs hgood hcap ht).1 hf (Chain472.chain5 held p raw hp hn))
#print axioms legal5

theorem legal6 {α : Type} (held : α) {p : List α} {raw : List Nat}
    (hp : p.length=19) (hn : (Join471.Trace471.rows held p raw).Nodup)
    (cs : List Pack474.C) (hgood : ∀ c ∈ cs, Pack474.good 6 c)
    (hf : (repeated (E 6) (split cs).1 ++ materialize 6 Prod.fst (split cs).2 ++ [0]) <:+: raw) :
    legal 96 96 (flags 18 none (split cs).2) := by
  have hz := Join471.Trace471.noRepeat_of_trace held p raw hn
  have hcap := (Caps476.cell_caps 6 (18+1) (by decide) raw
    (Literal470.pure6 hp hz (by decide : 0≤2)) cs hgood hf).2
  have ht := Local477.cell_adjacent 6 (18+1) (by decide) raw
    (Literal470.no_Y_overlong6 hp hz) (Join471.no_longX_after6 held hp hn) cs hgood hf
  exact legal_maximal 96 _ (no_max_run 6 18 96 _ (by decide) (by decide)
    cs raw hgood (from_cells 6 18 cs hgood hcap ht).1 hf (Chain472.chain6 held p raw hp hn))
#print axioms legal6

end MaxRun479
