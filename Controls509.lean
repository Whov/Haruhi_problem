import Run507

namespace Controls509
open Literal470 Join471 PeriodTable464 CropTable465 Defect464 Pack474
open MaxRun479 Chain472 Spacing468 Aggregate480

structure Controls (g r m : Nat) (raw : List Nat) where
  pure : ∀ e : Nat, e ≤ 2 → ¬ (repeated (E g) r ++ [e]) <:+: raw
  noY : ¬ (Y g ++ repeated (E g) (r-1)) <:+: raw
  noX : ∀ prev : Kind, ¬ (rawGroup g prev ++ X g ++ repeated (E g) (r-1) ++ [0]) <:+: raw
  chain : ∀ z ds, (rawDefect g z ++ encode g r ds ++ [0]) <:+: raw → ds.length < m

theorem budget (g R m : Nat) (hg : 4 ≤ g) (hR : 7 ≤ R)
    (raw xs : List Nat) (hc : Controls g (R+1) m raw) {N d : Nat}
    (hraw : (actual g xs ++ [0]) <:+: raw)
    (hpack : Partition467.Pack (P g) g xs N d) :
    ((m:ℤ)+1)*N ≤ (((m:ℤ)+1)*R-1)*d+((m:ℤ)+1)*(R+8) := by
  obtain ⟨cs,_,hN,hd,hgood,hrender⟩ := completeSpine g (by omega) hpack
  have hf := hrender.trans hraw
  obtain ⟨hLead,hcap⟩ := Caps476.cell_caps g (R+1) hg raw
    (hc.pure 0 (by decide)) cs hgood hf
  have ht := Local477.cell_adjacent g (R+1) hg raw hc.noY hc.noX cs hgood hf
  have hvalid := (Priced478.from_cells g R cs hgood hcap ht).1
  have hl := legal_maximal m _ (no_max_run g R m _ hg (by omega) cs raw hgood hvalid hf hc.chain)
  exact packed_budget g m R cs N d hR hN hd hgood hLead hcap ht hl

#print axioms budget
end Controls509
