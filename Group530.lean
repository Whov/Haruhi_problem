import Flank530
import PaidGroupSplit
namespace Group530
set_option maxHeartbeats 1000000
open SuperpermutationLowerBound SuperpermutationLowerBound.Refinement PaidMotif

def NoFlank (b R : ℕ) (ls : List ℕ) : Prop :=
  ∀ pre post, ls ≠ pre ++ (b-1) :: (piece b R ++ (b-1) :: post)

theorem group_mass {b R : ℕ} (hb : 1≤b) (hR : 2≤R)
    {ls g pre post : List ℕ} (he : ls=pre++g++post)
    (hflank : NoFlank b R ls)
    (hbin : ∀ x∈g, Binary b x) (hgood : g.IsChain (fun x y => groupRel b x y))
    (hsize : ∀ x ∈ g.splitBy altRel, x.length ≤ 2*R-1) :
    g.length ≤ (2*R-3)*(g.splitBy altRel).length+4 := by
  let xs := g.splitBy altRel
  let cap := 2*R-1
  have hjoin : Joined b xs := joined_of_split hgood
  have hmass := Toll530.endpoint_mass cap (by dsimp [cap]; omega) (xs.map List.length)
    (by simpa [cap,xs] using hsize) (by
      intro bef len aft hs hbf haf
      obtain ⟨before,rem,h1,h2,h3⟩ := List.map_eq_append_iff.mp hs
      have h3' : rem.map List.length=[len]++aft := h3
      obtain ⟨one,after,h4,h5,h6⟩ := List.map_eq_append_iff.mp h3'
      obtain ⟨x,hx⟩ := List.length_eq_one_iff.mp
        (show one.length=1 by simpa using congrArg List.length h5)
      subst one
      have hl : x.length=len := by simpa using h5
      have hsplit : xs=before++x::after := by simp [h1,h4]
      have hbefore : before≠[] := by intro hh; exact hbf (by simpa [hh] using h2.symm)
      have hafter : after≠[] := by intro hh; exact haf (by simpa [hh] using h6.symm)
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
      have ht := short_internal_loses_two hb hjoin hsplit hbefore (by simp) hlt halt
      dsimp [cap]; rw [←hl]; exact ht)
  have hflat_length (ys : List (List ℕ)) : (ys.map List.length).sum=ys.flatten.length := by
    induction ys with
    | nil => rfl
    | cons y ys ih => simp only [List.map_cons,List.sum_cons,List.flatten_cons,List.length_append,ih]
  rw [hflat_length] at hmass
  simpa only [xs,List.flatten_splitBy,List.length_map,
    show cap-2=2*R-3 by dsimp [cap]; omega] using hmass
#print axioms group_mass
end Group530
