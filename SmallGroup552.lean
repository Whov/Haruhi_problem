import Endpoints552
import PaidGroupSplit
import Group530
namespace SmallGroup552
set_option maxHeartbeats 1000000
open SuperpermutationLowerBound SuperpermutationLowerBound.Refinement PaidMotif Group530
open SuperpermutationLowerBound.Refinement.ChainReturns


theorem group_mass {b R r s : ℕ} (hb : 1≤b) (hR : 3≤R) (hr : 2≤r)
    {ls g pre post : List ℕ} (he : ls=pre++g++post)
    (hflank : NoFlank b R ls)
    {d : List ℕ} (hreal : RealizesChains (s-2) ls d)
    (hcap : ¬ CellFactor (s-2) (repeatedCells (cells b (R-1)) r) d)
    (hp : post≠[])
    (hbin : ∀ x∈g, Binary b x) (hgood : g.IsChain (fun x y => groupRel b x y))
    (hsize : ∀ x ∈ g.splitBy altRel, x.length ≤ 2*R-1) :
    (g.length:ℚ) ≤ (((2*R-3:ℕ):ℚ)-2/r)*((g.splitBy altRel).length:ℚ)+Endpoints552.endpointLoss r := by
  let xs := g.splitBy altRel
  let cap := 2*R-1
  have hjoin : Joined b xs := joined_of_split hgood
  have hn : ParityGroupCount.NoRun (2*R-3) r (xs.map List.length) := by
    have H := no_full_length_run s b (R-1) r hb (by omega) (by omega) hreal hcap
      (xs:=xs) (by simpa [xs] using he) hp hjoin
      (fun x hx => alternate_in_split hbin hx)
    simpa only [show 2*(R-1)-1=2*R-3 by omega] using H
  have hInt : ∀ before after x, xs=before++x::after → before≠[] → after≠[] →
      x.length=2*R-3 ∨ x.length+2≤2*R-3 := by
    intro before after x hsplit hbefore hafter
    obtain ⟨r,rest,hr⟩ := List.exists_cons_of_ne_nil hafter
    subst after
    let l := before.getLast hbefore
    let ps := before.dropLast
    have hp : before=ps++[l] := (List.dropLast_append_getLast hbefore).symm
    have hjoinL := hjoin ps (r::rest) l x (by simp [hsplit,hp,List.append_assoc])
    have hjoinR := hjoin before rest x r hsplit
    have halt := alternate_in_split hbin (show x∈xs by simp [hsplit])
    have hsz := hsize x (show x∈xs by simp [hsplit])
    have hlt : x.length < cap := by
      by_contra hf
      have hlen : x.length = 2*R-1 := by dsimp [cap] at hf; omega
      have hm : x = piece b R := by
        rcases halt with h | h
        · exact alternate_unique h (alternate_lengths _ _ _) (hlen.trans (piece_length b R (by omega)).symm)
        · cases x with
          | nil => simp at hlen; omega
          | cons a as =>
            have hA := h.1
            have hB := Option.some.inj hjoinL.2
            omega
      have hln : l≠[] := by intro h; simp [h] at hjoinL
      have hrn : r≠[] := by intro h; simp [h] at hjoinR
      have vl : l.getLast hln = b-1 := Option.some.inj
        ((List.getLast?_eq_some_getLast hln).symm.trans hjoinL.1)
      have vr : r.head hrn = b-1 := Option.some.inj
        ((List.head?_eq_some_head hrn).symm.trans hjoinR.2)
      have hl' : l=l.dropLast++[b-1] := by rw [←vl]; exact (List.dropLast_append_getLast hln).symm
      have hr' : r=(b-1)::r.tail := by rw [←vr]; exact (by cases r with | nil => contradiction | cons z zs => rfl)
      apply hflank (pre++ps.flatten++l.dropLast) (r.tail++rest.flatten++post)
      have hflat := List.flatten_splitBy altRel g
      conv_lhs => rw [he,←hflat]
      change pre ++ xs.flatten ++ post = _
      rw [hsplit,hp,hm]
      simp only [List.flatten_append,List.flatten_cons,List.flatten_nil,List.append_nil]
      conv_lhs => rw [hl',hr']
      simp [List.append_assoc]
    have hodd := joined_internal_odd hb hjoin hsplit hbefore (by simp) halt
    have hlt' : x.length < 2*R-1 := hlt
    omega
  have H := Endpoints552.endpoints r (2*R-3) hr (by omega) xs List.length hn
    (fun x hx => by have h := hsize x hx; omega) hInt
  have e : (xs.map List.length).sum=xs.flatten.length := by rw [List.length_flatten]
  rw [e, show xs.flatten=g by simp [xs,List.flatten_splitBy]] at H
  exact H
#print axioms group_mass
end SmallGroup552
