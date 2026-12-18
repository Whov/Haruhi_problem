import Transport531
import Mixed535
namespace Transport537
open Controls509 Join471 Literal470 Ledger465 Defect464 PeriodTable464 CropTable465 Chain472 FixedHeld447 Transport511
set_option maxHeartbeats 2000000
theorem transfer {g r ry : Nat} (hg : 4 ≤ g) (hr : 3 ≤ r)
    (hR : ReturnData g r (g*(2*g+1)) ry) (hCore : LiteralY531.ScalarHit g)
    (hHit : Mixed535.Hit g r)
    {α : Type} (held : α) {p : List α} {raw : List Nat}
    (hp : p.length = 3*g+1) (hn : (Trace471.rows held p raw).Nodup) :
    Controls g r (g*(2*g+1)) raw := by
  have hz := Trace471.noRepeat_of_trace held p raw hn
  have pure (e : Nat) (he : e≤2) : ¬ (repeated (E g) r ++ [e]) <:+: raw := by
    exact reject hp hz (i:=0) (j:=0) (head_rep (by omega) (head_E hg)) (by omega) (by omega) (by simpa using hR.main.symm)
  have mixed : MixedForbidden g r raw := by
    intro hi
    have hm : ¬ (CropTable465.crop g r ++ [0]) <:+: raw := by
      apply reject hp hz (u := 2) (i := 3*g-3) (j := 0)
      · rfl
      · omega
      · omega
      · simpa using hR.xy.symm
    exact hm ((mixed_infix g r 0 hg).trans hi)
  have bx : ¬ (repeated (gapWord g r (X g)) (g*(2*g+1)) ++ [0]) <:+: raw := by
    exact reject hp hz (i:=0) (j:=0) (head_rep (Nat.mul_pos (by omega) (by omega)) (head_gap hg hr _)) (by omega) (by omega) (by simpa using hR.homoX.symm)
  have by' : ¬ (repeated (gapWord g r (Y g)) 4 ++ [0]) <:+: raw :=
    ActualY531.no_fourY g r hg (by omega)
      hCore hR.main hp hz
  refine ⟨pure,?_,?_,?_⟩
  · intro hi
    have hY : ¬ (yc g r ++ [2]) <:+: raw := by
      apply reject hp hz (u := 0) (i := 3*g-1) (j := 0)
      · rfl
      · omega
      · omega
      · simpa using hR.plY.symm
    exact hY ((leftY_infix g r hg (by omega)).trans hi)
  · intro prev hi
    have hX : ¬ ((suffixWord (3*g) ++ X g ++ repeated (E g) (r-1)) ++ [0]) <:+: raw := by
      apply reject hp hz (u := 2) (i := 0) (j := 2)
      · rfl
      · omega
      · omega
      · simpa using hR.plX.symm
    exact hX ((longX_context g r 0 hg prev).trans hi)
  · intro z ds hz
    have ho := ordered_tail (ordered_of_factor g r hg hr raw mixed z ds hz)
    have hi : (encode g r ds ++ [0]) <:+: raw :=
      (show (encode g r ds ++ [0]) <:+: (rawDefect g z ++ encode g r ds ++ [0]) from
        ⟨rawDefect g z,[],by simp [List.append_assoc]⟩).trans hz
    obtain ⟨y,x,hds⟩ := monotone_blocks ds ho
    have yy : y < 4 := by
      by_contra! h
      apply by'
      apply (hom_infix g r 4 hg hr .Y ds ?_).trans hi
      refine ⟨[], List.replicate (y-4) .Y ++ List.replicate x .X, ?_⟩
      rw [List.nil_append,←List.append_assoc,←List.replicate_add,show 4+(y-4)=y by omega,←hds]
    have xx : x < g*(2*g+1) := by
      by_contra! h
      apply bx
      apply (hom_infix g r _ hg hr .X ds ?_).trans hi
      refine ⟨List.replicate y .Y,List.replicate (x-g*(2*g+1)) .X,?_⟩
      rw [List.append_assoc,←List.replicate_add,show g*(2*g+1)+(x-g*(2*g+1))=x by omega,←hds]
    have mm : 0<y → x≤2*g-3 := by
      intro hy
      by_contra! hx
      apply Mixed535.no_mixed g r hg hr hp (Trace471.noRepeat_of_trace held p raw hn) hHit
      apply List.IsInfix.trans _ hi
      let k := 2*g-3
      have hd : ds = List.replicate (y-1) .Y ++ [.Y] ++ List.replicate k .X ++ [.X] ++ List.replicate (x-k-1) .X := by
        have hy1 : y-1+1=y := by omega
        have hx1 : k+(1+(x-k-1))=x := by dsimp [k] at *; omega
        calc
          ds = List.replicate (y-1+1) .Y ++ List.replicate (k+(1+(x-k-1))) .X := by rw [hy1,hx1,←hds]
          _ = _ := by simp only [List.replicate_add,List.replicate_one,List.append_assoc]
      have hyw : Fast535.raw (Mixed535.y g) = rawDefect g .Y := by
        simp [Mixed535.y,Fast535.raw,Fast535.aa,Fast535.long,Fast535.short,rawDefect,CropTable465.Y,PeriodTable464.Ytail,PeriodTable464.A,List.append_assoc]
      refine ⟨encode g r (List.replicate (y-1) .Y) ++ Fast535.raw (Fast535.j g r),
        rawDefect g .X ++ encode g r (List.replicate (x-k-1) .X) ++ [0],?_⟩
      rw [hyw,hd]
      simp only [encode_append,encode_rep,List.append_assoc,Fast535.raw_j]
      simp [encode,gapWord,List.append_assoc,rawDefect,k]
    have p : 2*g < g*(2*g+1) := by
      have hmul := Nat.mul_le_mul_left g (show 3≤2*g+1 by omega)
      omega
    simp only [hds,List.length_append,List.length_replicate]
    by_cases hzero : y=0
    · omega
    · have := mm (by omega)
      omega


#print axioms transfer
end Transport537
