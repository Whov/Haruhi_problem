import Aggregate480
namespace Aggregate509
open Aggregate480 Spine473 Spacing468 Priced478 MaxRun479
theorem budget5 {α : Type} (held : α) {p : List α} {raw xs : List Nat}
    {N d : Nat} (hp : p.length=16) (hn : (Join471.Trace471.rows held p raw).Nodup)
    (hraw : (Pack474.actual 5 xs ++ [0]) <:+: raw)
    (hpack : Partition467.Pack (Pack474.P 5) 5 xs N d) :
    (71:ℤ)*N ≤ 2058*d+2627 := by
  obtain ⟨cs,_,hN,hd,hgood,hrender⟩ := Pack474.completeSpine 5 (by decide) hpack
  have hf := hrender.trans hraw
  have hz := Join471.Trace471.noRepeat_of_trace held p raw hn
  obtain ⟨hLead,hcap⟩ := Caps476.cell_caps 5 (29+1) (by decide) raw
    (Literal470.pure5 hp hz (by decide : 0≤2)) cs hgood hf
  have ht := Local477.cell_adjacent 5 (29+1) (by decide) raw
    (Literal470.no_Y_overlong5 hp hz) (Join471.no_longX_after5 held hp hn) cs hgood hf
  have hl := legal5 held hp hn cs hgood hf
  exact packed_budget 5 70 29 cs N d (by decide) hN hd hgood hLead hcap ht hl
#print axioms budget5

theorem budget6 {α : Type} (held : α) {p : List α} {raw xs : List Nat}
    {N d : Nat} (hp : p.length=19) (hn : (Join471.Trace471.rows held p raw).Nodup)
    (hraw : (Pack474.actual 6 xs ++ [0]) <:+: raw)
    (hpack : Partition467.Pack (Pack474.P 6) 6 xs N d) :
    (97:ℤ)*N ≤ 1745*d+2522 := by
  obtain ⟨cs,_,hN,hd,hgood,hrender⟩ := Pack474.completeSpine 6 (by decide) hpack
  have hf := hrender.trans hraw
  have hz := Join471.Trace471.noRepeat_of_trace held p raw hn
  obtain ⟨hLead,hcap⟩ := Caps476.cell_caps 6 (18+1) (by decide) raw
    (Literal470.pure6 hp hz (by decide : 0≤2)) cs hgood hf
  have ht := Local477.cell_adjacent 6 (18+1) (by decide) raw
    (Literal470.no_Y_overlong6 hp hz) (Join471.no_longX_after6 held hp hn) cs hgood hf
  have hl := legal6 held hp hn cs hgood hf
  exact packed_budget 6 96 18 cs N d (by decide) hN hd hgood hLead hcap ht hl
#print axioms budget6

theorem score5 {α : Type} (held : α) {p : List α} {raw xs : List Nat}
    {N d L K : Nat} (hp : p.length=16) (hn : (Join471.Trace471.rows held p raw).Nodup)
    (hraw : (Pack474.actual 5 xs ++ [0]) <:+: raw)
    (hpack : Partition467.Pack (Pack474.P 5) 5 xs N d)
    (hG : K+1≤2*N+1)
    (hgap : 2*(L+K+1)+2*d≤58*(K+1)+52) :
    (2058:ℤ)*(2*4116*(L+K)-2*119293*K) ≤ 936464088 := by
  have hg0 : (K:ℤ)+1 ≤ 2*N+1 := by exact_mod_cast hG
  have hw0 : 2*((L:ℤ)+K+1)+2*d ≤ 58*((K:ℤ)+1)+52 := by exact_mod_cast hgap
  exact Endpoint466.transfer 71 2058 58 N d L K 2627 52 4116 119293
    (by decide) (by decide) (by decide) hg0 (by decide)
    (budget5 held hp hn hraw hpack) (by linarith)
#print axioms score5

theorem score6 {α : Type} (held : α) {p : List α} {raw xs : List Nat}
    {N d L K : Nat} (hp : p.length=19) (hn : (Join471.Trace471.rows held p raw).Nodup)
    (hraw : (Pack474.actual 6 xs ++ [0]) <:+: raw)
    (hpack : Partition467.Pack (Pack474.P 6) 6 xs N d)
    (hG : K+1≤2*N+1)
    (hgap : 2*(L+K+1)+2*d≤82*(K+1)+74) :
    (1745:ℤ)*(2*3490*(L+K)-2*142993*K) ≤ 955471260 := by
  have hg0 : (K:ℤ)+1 ≤ 2*N+1 := by exact_mod_cast hG
  have hw0 : 2*((L:ℤ)+K+1)+2*d ≤ 82*((K:ℤ)+1)+74 := by exact_mod_cast hgap
  exact Endpoint466.transfer 97 1745 82 N d L K 2522 74 3490 142993
    (by decide) (by decide) (by decide) hg0 (by decide)
    (budget6 held hp hn hraw hpack) (by linarith)
#print axioms score6

end Aggregate509
