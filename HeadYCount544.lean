import ChainHead543
namespace HeadYCount544
open Ledger465 Chain472 PeriodTable464 CropTable465 ChainHead543 Defect464 FixedHeld447 Literal470
theorem tight_count (z : Defect) (ds : List Defect) (rx ry : Nat)
    (hry : 2≤ry) (ho : ordered (z::ds))
    (hx : ¬ List.replicate rx Defect.X <:+: ds)
    (hy : ¬ List.replicate ry Defect.Y <:+: (z::ds)) :
    ds.length < rx+ry-2 := by
  obtain ⟨y,x,e⟩ := monotone_blocks (z::ds) ho
  have hyl : y<ry := by
    by_contra! hh
    apply hy
    refine ⟨[],List.replicate (y-ry) .Y ++ List.replicate x .X,?_⟩
    rw [List.nil_append,←List.append_assoc,←List.replicate_add,show ry+(y-ry)=y by omega]
    exact e.symm
  by_cases h0 : y=0
  · subst y
    simp only [List.replicate_zero,List.nil_append] at e
    have hx0 : 0<x := by
      cases x with
      | zero => simp at e
      | succ => omega
    have e' : ds=List.replicate (x-1) .X := by
      rw [show x=(x-1)+1 by omega,List.replicate_succ] at e
      exact (List.cons.inj e).2
    have hb : x-1<rx := by
      by_contra! hh
      apply hx
      refine ⟨[],List.replicate (x-1-rx) .X,?_⟩
      rw [List.nil_append,←List.replicate_add,show rx+(x-1-rx)=x-1 by omega]
      exact e'.symm
    simp only [e',List.length_replicate]
    omega
  · have e' : ds=List.replicate (y-1) .Y ++ List.replicate x .X := by
      rw [show y=(y-1)+1 by omega,List.replicate_succ,List.cons_append] at e
      exact (List.cons.inj e).2
    have hb : x<rx := by
      by_contra! hh
      apply hx
      refine ⟨List.replicate (y-1) .Y,List.replicate (x-rx) .X,?_⟩
      rw [List.append_assoc,←List.replicate_add,show rx+(x-rx)=x by omega]
      exact e'.symm
    simp only [e',List.length_append,List.length_replicate]
    omega

theorem tight_ordered (g r rx : Nat) (hg : 4≤g) (hr : 3≤r)
    (raw : List Nat) (hm : MixedForbidden g r raw)
    (hx : ¬ (repeated (gapWord g r (X g)) rx ++ [0]) <:+: raw)
    (hy : ¬ (Y g ++ repeated (gapWord g r (Y g)) 3 ++ [0]) <:+: raw)
    (z : Defect) (ds : List Defect)
    (hc : (rawDefect g z ++ encode g r ds ++ [0]) <:+: raw) :
    ds.length < rx+2 := by
  apply lt_of_lt_of_le (tight_count z ds rx 4 (by decide) (ordered_of_factor g r hg hr raw hm z ds hc) ?_ ?_) (by omega)
  · intro h
    have hi : (encode g r ds ++ [0]) <:+: raw :=
      (show (encode g r ds ++ [0]) <:+: (rawDefect g z ++ encode g r ds ++ [0]) from
        ⟨rawDefect g z,[],by simp [List.append_assoc]⟩).trans hc
    exact hx ((hom_infix g r rx hg hr .X ds h).trans hi)
  · intro h
    have hi := (head_inf g r hg hr (show List.replicate 4 Defect.Y≠[] by simp) h).trans
      (show (headed g r (z::ds) ++ [0]) <:+: raw from hc)
    change (headed g r (.Y::List.replicate 3 .Y) ++ [0]) <:+: raw at hi
    exact hy (by simpa only [headed,encode_rep,rawDefect] using hi)
#print axioms tight_ordered
end HeadYCount544
