import Headed543
import Transport535
namespace ChainHead543
open FixedHeld447 Literal470 Defect464 PeriodTable464 CropTable465 Chain472 Controls509 Transport511 Join471 Ledger465

def headed (g r : Nat) : List Defect → List Nat
  | [] => []
  | z::ds => rawDefect g z ++ encode g r ds

theorem head_append (g r : Nat) {a : List Defect} (ha : a≠[]) (b : List Defect) :
    headed g r (a++b)=headed g r a ++ encode g r b := by
  cases a with
  | nil => contradiction
  | cons z a => simp [headed,encode_append,List.append_assoc]

theorem head_inf (g r : Nat) (hg : 4≤g) (hr : 3≤r)
    {t s : List Defect} (ht : t≠[]) (hf : t <:+: s) :
    (headed g r t ++ [0]) <:+: (headed g r s ++ [0]) := by
  obtain ⟨a,b,hs⟩ := hf
  obtain ⟨c,hc⟩ := encode_zero g r hg hr b
  rw [←hs]
  cases a with
  | nil =>
    refine ⟨[],c,?_⟩
    simp only [List.nil_append,head_append g r ht,List.append_assoc,hc]
    simp
  | cons z a =>
    cases t with
    | nil => contradiction
    | cons t ts =>
      refine ⟨rawDefect g z ++ encode g r a ++ repeated (E g) (r-2),c,?_⟩
      simp [headed,encode_append,encode_cons,gapWord,List.append_assoc,hc]

theorem tightened {g r ry : Nat} (hg : 4≤g) (hr : 3≤r)
    (hR : ReturnData g r (g*(2*g+1)) ry) (hX : Fast535.Hit g r)
    (hCore : LiteralY531.ScalarHit g)
    {α : Type} (held : α) {p : List α} {raw : List Nat}
    (hp : p.length=3*g+1) (hn : (Trace471.rows held p raw).Nodup) :
    Controls g r (g+3) raw := by
  have hz := Trace471.noRepeat_of_trace held p raw hn
  have base := Transport535.transfer hg hr hR hX hCore held hp hn
  have mixed : MixedForbidden g r raw := by
    intro hi
    have hm : ¬ (CropTable465.crop g r ++ [0]) <:+: raw := by
      apply reject hp hz (u := 2) (i := 3*g-3) (j := 0)
      · rfl
      · omega
      · omega
      · simpa using hR.xy.symm
    exact hm ((mixed_infix g r 0 hg).trans hi)
  refine ⟨base.pure,base.noY,base.noX,?_⟩
  intro z ds h
  have ho := ordered_of_factor g r hg hr raw mixed z ds h
  have hx : ¬ List.replicate (g+1) Defect.X <:+: (z::ds) := by
    intro hf
    have ht : List.replicate (g+1) Defect.X ≠ [] := by simp
    have hh := (head_inf g r hg hr ht hf).trans (show (headed g r (z::ds) ++ [0]) <:+: raw from h)
    have hh' : (X g ++ repeated (gapWord g r (X g)) g ++ [0]) <:+: raw := by
      change (headed g r (.X::List.replicate g .X) ++ [0]) <:+: raw at hh
      simpa only [headed,encode_rep,rawDefect] using hh
    exact Headed543.no_headedX g r hg hp hz hX hh'
  have hy : ¬ List.replicate 4 Defect.Y <:+: (z::ds) := by
    intro hf
    have ht : List.replicate 4 Defect.Y ≠ [] := by simp
    have hh := (head_inf g r hg hr ht hf).trans (show (headed g r (z::ds) ++ [0]) <:+: raw from h)
    have hh' : (Y g ++ repeated (gapWord g r (Y g)) 3 ++ [0]) <:+: raw := by
      change (headed g r (.Y::List.replicate 3 .Y) ++ [0]) <:+: raw at hh
      simpa only [headed,encode_rep,rawDefect] using hh
    exact Headed543.no_headedY g r hg (by omega) hCore hR.main hp hz hh'
  have hlen := Transport531.tight_ordered_run_bound (z::ds) (g+1) 4 ho hx hy
  simp only [List.length_cons] at hlen
  omega
#print axioms tightened
end ChainHead543
