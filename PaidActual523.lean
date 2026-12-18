import SuperpermutationLowerBound.Refinement.ReturnPeriod
import PaidBranchFinish
import SlotGeometry
import PaidLocal523

namespace PaidActual523
open SuperpermutationLowerBound SuperpermutationLowerBound.Refinement
open SuperpermutationLowerBound.Refinement.ChainReturns
open SuperpermutationLowerBound.Refinement.SlotDetector

theorem cells_pair (x k : ℕ) :
    PaidMotif.cells x (k+1) =
      repeatedCells (completedPair (x-1) x) k ++ completedChain (x-1) := by
  induction k with
  | zero => simp [PaidMotif.cells,PaidMotif.piece,completedChains,alternatingLengths,repeatedCells]
  | succ k ih =>
    simp only [PaidMotif.cells,PaidMotif.piece, Nat.add_sub_cancel] at ih ⊢
    simp only [alternatingLengths, completedChains, repeatedCells, completedPair]
    rw [List.append_assoc, ih]
    simp [List.append_assoc,completedPair]

private theorem g_power (n : ℕ) (hn : 7≤n) (k : ℕ) (u : Fin (n+1)) :
    (((cellG n hn)^k) u).val = PaidLocal523.iter (PaidLocal523.g n) k u.val := by
  induction k generalizing u with
  | zero => simp [PaidLocal523.iter]
  | succ k ih =>
    rw [pow_succ, Equiv.Perm.mul_apply, ih]
    rfl

private theorem b_eval (n : ℕ) (hn : 12≤n) (u : Fin (n+1)) :
    ((cellRho n (by omega) * (cellG n (by omega))⁻¹) u).val = PaidLocal523.b n u.val := by
  change PaidLocal523.rho n (PaidLocal523.gi n u.val) = _
  exact PaidLocal523.b_eq n u.val hn (by omega)

private theorem g_max (m : ℕ) (hm : 4≤m) :
    (cellG (3*m) (by omega))^(2*m-1) = (cellG (3*m) (by omega))⁻¹ := by
  apply eq_inv_iff_mul_eq_one.mpr
  rw [← pow_succ, show 2*m-1+1=2*m by omega]
  exact cellG_return_residue0 m (by omega)


private theorem chart_core (m : ℕ) (hm : 5≤m) (i : Fin (3*m+1)) :
    let n := 3*m
    let hn : 7≤n := by omega
    let G := cellG n hn
    let rho := cellRho n hn
    let B := rho * G⁻¹
    (G^(m+1)*B^2*rho*G^(m+2)) (cellY n hn i) =
      cellY n hn ⟨PaidLocal523.rot n i.val, by
        dsimp [PaidLocal523.rot]; split_ifs <;> omega⟩ := by
  dsimp only
  let n := 3*m
  let hn : 7≤n := by dsimp [n]; omega
  let G := cellG n hn
  let rho := cellRho n hn
  let B := rho * G⁻¹
  let j := G (G ((G^m) (cellY n hn i)))
  let k := B (B (rho j))
  have he₁ : G^(m+1)=G*G^m := pow_succ' G m
  have he₂ : G^(m+2)=G*(G*G^m) := by rw [pow_succ',pow_succ']
  change (G^(m+1)*B^2*rho*G^(m+2)) (cellY n hn i) = _
  rw [he₁,he₂]
  apply Fin.ext
  simp only [pow_succ, pow_zero, one_mul, Equiv.Perm.mul_apply, Equiv.Perm.one_apply]
  change PaidLocal523.g n (((G^m) k).val) = _
  rw [g_power]
  have kj : k.val = PaidLocal523.b n (PaidLocal523.b n (PaidLocal523.rho n j.val)) := by
    dsimp only [k]
    rw [b_eval n (by dsimp [n]; omega)]
    change PaidLocal523.b n ((B (rho j)).val) = _
    rw [b_eval n (by dsimp [n]; omega)]
    rfl
  have ji : j.val = PaidLocal523.g n (PaidLocal523.g n
      (PaidLocal523.h n (PaidLocal523.y n i.val))) := by
    change PaidLocal523.g n (PaidLocal523.g n (((G^m) (cellY n hn i)).val)) = _
    rw [g_power, PaidLocal523.half_turn m _ (by omega) (by have := (cellY n hn i).isLt; omega)]
    rfl
  have hk : k.val ≤ 3*m := by have := k.isLt; dsimp [n] at this; omega
  rw [PaidLocal523.half_turn m _ (by omega) hk, kj, ji]
  exact PaidLocal523.symbolic_chart m i.val (by omega) (by omega)

private theorem exclude_short {n : ℕ} (hn : 12≤n)
    {hk : 7≤n+1} {p : OverlapPath (n+1)} {hp : IsBlockAligned p}
    (seg : BlockAlignedLightSegment hk p hp) (ws xs ys tx ty : List Bool)
    (hx : ws=xs++false::tx) (hy : ws=ys++false::ty)
    (horder : (cellWord (n-2) xs).length < (cellWord (n-2) ys).length)
    (hh : ∀ i : Fin (n+1),
      (cellNormalization n (by omega) xs).symm
        (cellY n (by omega) ⟨prefixRotateIndex (n+1) n 6 i.val,
           prefixRotateIndex_lt (by omega) i.isLt⟩) =
        (cellNormalization n (by omega) ys).symm (cellY n (by omega) i)) :
    ¬CellFactor (n-2) ws seg.deficitString := by
  obtain ⟨v,he⟩ : ∃ v, n=v+7 := ⟨n-7,by omega⟩
  subst n
  rw [show v+7-2=v+5 by omega]
  apply exclusion seg ws xs ys false false tx ty hx hy 0 0 6 0
    (by simp) (by simp) (by simp <;> omega) (by simp <;> omega)
    (by simpa only [Nat.add_zero,show v+7-2=v+5 by omega] using horder)
  intro i
  have hrot : (⟨prefixRotateIndex (v+8) (v+7) 0 i.val,
        prefixRotateIndex_lt (by omega) i.isLt⟩ : Fin (v+8)) = i := by
    apply Fin.ext
    unfold prefixRotateIndex
    split_ifs with hi
    · simpa only [Nat.zero_add] using Nat.mod_eq_of_lt hi
    · rfl
  change (norm xs).symm (cellY (v+7) (by omega)
    ⟨prefixRotateIndex (v+8) (v+7) 6 i.val, _⟩) =
    (norm ys).symm (cellY (v+7) (by omega)
    ⟨prefixRotateIndex (v+8) (v+7) 0 i.val, _⟩)
  rw [hrot]
  exact hh i

theorem cap_two (m : ℕ) (hm : 5≤m) (R : ℕ) (hR : 3≤R)
    (pair_return : (cellNormalization (3*m) (by omega) (completedPair (2*m-2) (2*m-1)))^R=1) :
    PaidMotif.HasPaidCap m R 2 := by
  intro hk p hp seg
  let n := 3*m
  have hn : 7≤n := by dsimp [n]; omega
  let G := cellG n hn
  let rho := cellRho n hn
  let B := rho * G⁻¹
  let xs := List.replicate (m+1) false
  let mid := List.replicate (m-4) false
  let A := completedChain (2*m-2)
  let M := PaidMotif.cells (2*m-1) R
  let K := repeatedCells (completedPair (2*m-2) (2*m-1)) (R-1)
  let ys := M ++ K ++ mid
  let ws := repeatedCells M 2
  have hR' : R-1+1=R := by omega
  have hMA : M = K ++ A := by
    simpa only [M,K,A,hR',show 2*m-1-1=2*m-2 by omega] using
      cells_pair (2*m-1) (R-1)
  have hAN : A = xs ++ (mid ++ [true]) := by
    dsimp [A,xs,mid,completedChain]
    rw [show 2*m-2-1=m+1+(m-4) by omega, List.replicate_add, List.append_assoc]
  have hNA : A = mid ++ (xs ++ [true]) := by
    dsimp [A,xs,mid,completedChain]
    rw [show 2*m-2-1=m-4+(m+1) by omega, List.replicate_add, List.append_assoc]
  have hy : ws = ys ++ (xs ++ [true]) := by
    simp only [ws,repeatedCells,List.append_nil,ys]
    conv_lhs => arg 2; rw [hMA,hNA]
    simp [List.append_assoc]
  have hx0 : ∃ t, M = xs ++ false :: t := by
    have hM : M = completedPair (2*m-2) (2*m-1) ++
          (repeatedCells (completedPair (2*m-2) (2*m-1)) (R-2) ++ A) := by
      rw [hMA]
      unfold K
      rw [show R-1=(R-2)+1 by omega,repeatedCells,List.append_assoc]
    have hP : completedPair (2*m-2) (2*m-1) =
        (xs ++ (mid ++ [true])) ++ completedChain (2*m-1) := by
      change A ++ _ = _
      rw [hAN]
    rw [hM]
    nth_rewrite 1 [hP]
    have hh : mid = false :: List.replicate (m-5) false := by
      dsimp [mid]; rw [show m-4=(m-5)+1 by omega,List.replicate_succ]
    rw [hh]
    refine ⟨List.replicate (m-5) false ++ [true] ++ completedChain (2*m-1) ++
        (repeatedCells (completedPair (2*m-2) (2*m-1)) (R-2) ++ A), ?_⟩
    simp only [List.append_assoc,List.cons_append]
  obtain ⟨tail,htail⟩ := hx0
  have hx : ws = xs ++ false :: (tail ++ M) := by
    simp only [ws,repeatedCells,List.append_nil]
    conv_lhs => arg 1; rw [htail]
    simp [List.append_assoc]
  have hyl : (cellWord (n-2) xs).length < (cellWord (n-2) ys).length := by
    calc
      _ < (cellWord (n-2) M).length := by
        rw [htail,cellWord_append,cellWord_cons]
        simp only [List.length_append]
        have e : 0 < (cellDigits (n-2) false).length := by simp [cellDigits]
        omega
      _ ≤ _ := by
        dsimp only [ys]
        simp only [cellWord_append,List.length_append]
        omega
  let N := cellNormalization n hn
  have hB : N (completedChain (2*m-1)) = B := by
    change cellNormalization n hn (completedChain (2*m-1)) = _
    rw [completedChain_normalization n hn _ (by omega)]
    dsimp [G,B,rho,n]
    rw [g_max m (by omega)]
  have hN : N (M ++ completedChain (2*m-1)) = 1 := by
    rw [hMA, List.append_assoc, ← show completedPair (2*m-2) (2*m-1) =
        A ++ completedChain (2*m-1) from rfl]
    -- K is r-1 copies; append one, then use the public return.
    rw [show N (K ++ completedPair (2*m-2) (2*m-1)) =
      (N (completedPair (2*m-2) (2*m-1))) ^ R by
        dsimp only [K,N]
        rw [cellNormalization_append,repeatedCells_normalization,← pow_succ',hR']]
    exact pair_return
  have hNM : N M = B⁻¹ := by
    change N (M ++ completedChain (2*m-1)) = _ at hN
    rw [show N (M ++ completedChain (2*m-1)) = N (completedChain (2*m-1)) * N M
      from cellNormalization_append n hn M _ ,hB] at hN
    calc N M = B⁻¹ * (B * N M) := by group
      _ = B⁻¹ := by rw [hN,mul_one]
  have htot : N ws = (B⁻¹)^2 := by
    dsimp only [N,ws]
    rw [repeatedCells_normalization]
    change (N M)^2 = _
    rw [hNM]
  have hxs : N xs = G^(m+1) := cellNormalization_replicate_false n hn _
  have hbud : N (xs ++ [true]) = rho*G^(m+2) := by
    change cellNormalization n hn (xs ++ [true]) = _
    rw [cellNormalization_append,cellNormalization_singleton_true]
    change rho*G*N xs = _
    rw [hxs,mul_assoc, ← pow_succ']
  have hNY : N ys = (rho*G^(m+2))⁻¹ * (B⁻¹)^2 := by
    have hsp : N ws = N (xs ++ [true]) * N ys := by
      rw [hy]; exact cellNormalization_append n hn _ _
    rw [htot,hbud] at hsp
    calc N ys = (rho*G^(m+2))⁻¹ * (rho*G^(m+2) * N ys) := by group
     _ = _ := by rw [← hsp]
  have hratio : N xs * (N ys)⁻¹ = G^(m+1) * B^2 * rho * G^(m+2) := by
    rw [hxs,hNY]
    group
  have hchart (i : Fin (n+1)) :
      (N xs * (N ys)⁻¹) (cellY n hn i) =
      cellY n hn ⟨PaidLocal523.rot n i.val, by
        dsimp [PaidLocal523.rot]; split_ifs <;> omega⟩ := by
    rw [hratio]
    exact chart_core m hm i
  apply exclude_short (n:=n) (by dsimp [n]; omega) seg ws xs ys
    (tail ++ M) (List.replicate m false ++ [true]) hx
    (by simpa [xs,List.replicate_succ] using hy) hyl
  intro i
  have hr : prefixRotateIndex (n+1) n 6 i.val = PaidLocal523.rot n i.val := by
    have hi : i.val ≤ n := by omega
    unfold prefixRotateIndex PaidLocal523.rot
    by_cases hn' : i.val = n
    · simp [hn']
    · have hi' : i.val < n := by omega
      rw [if_pos hi',if_neg hn']
      by_cases hs : i.val+6<n
      · rw [if_pos hs, Nat.add_comm 6, Nat.mod_eq_of_lt hs]
      · rw [if_neg hs,show 6+i.val=n+(i.val+6-n) by omega, Nat.add_mod_left,
            Nat.mod_eq_of_lt (by dsimp [n] at *; omega)]
  apply (N xs).injective
  rw [Equiv.apply_symm_apply]
  have he := (hchart i).symm
  rw [Equiv.Perm.mul_apply] at he
  change _ = N xs ((N ys)⁻¹ (cellY n hn i))
  exact (congrArg (cellY n hn) (Fin.ext hr)).trans he

private theorem publicRadius_ge (m : ℕ) (hm : 4≤m) : 3≤GeneralAlt.publicReturn m := by
  let n := 3*m
  change 3≤SuperpermutationBounds.ChainReturns.returnZero n
  have hn : 12≤n := by dsimp [n]; omega
  unfold SuperpermutationBounds.ChainReturns.returnZero
  split_ifs with h7
  · omega
  · obtain ⟨hu,hun,_⟩ := SuperpermutationBounds.ChainReturns.inverseSeven_spec (by omega : 2≤n) h7
    let u := SuperpermutationBounds.ChainReturns.inverseSeven n
    change 3≤u*(n-u)
    by_cases h : 3≤u
    · have H := Nat.mul_le_mul h (show 1≤n-u by dsimp [u]; omega)
      simpa using H
    · have H := Nat.mul_le_mul (show 1≤u by exact hu) (show 3≤n-u by dsimp [u] at *; omega)
      simpa using H

theorem public_pair_return (m : ℕ) (hm : 6≤m) :
    (cellNormalization (3*m) (by omega) (completedPair (2*m-2) (2*m-1)))^
      GeneralAlt.publicReturn m=1 := by
  let R := GeneralAlt.publicReturn m
  let G := cellG (3*m) (by omega)
  let rho := cellRho (3*m) (by omega)
  rw [completedPair_normalization _ _ _ _ (by omega) (by omega)]
  have hh : ((rho*G^(2*m-2))*(rho*G^(2*m-1)))^R = 1 := by
    simpa only [mul_assoc] using alternating_pair_power m (by omega) (by omega)
  simpa only [mul_assoc] using reversed_pair_return (rho*G^(2*m-1)) (rho*G^(2*m-2)) R hh


theorem public_motif_norm (m : ℕ) (hm : 6≤m) :
    cellNormalization (3*m) (by omega) (PaidMotif.cells (2*m-1) (GeneralAlt.publicReturn m)) =
      (cellRho (3*m) (by omega) * (cellG (3*m) (by omega))⁻¹)⁻¹ := by
  let n := 3*m
  let G := cellG n (by dsimp [n]; omega)
  let rho := cellRho n (by dsimp [n]; omega)
  let B := rho*G⁻¹
  let R := GeneralAlt.publicReturn m
  let N := cellNormalization n (by dsimp [n]; omega)
  let P := completedPair (2*m-2) (2*m-1)
  let M := PaidMotif.cells (2*m-1) R
  have hR : 3≤R := publicRadius_ge m (by omega)
  have hR' : R-1+1=R := by omega
  have hsplit : M ++ completedChain (2*m-1) = repeatedCells P (R-1) ++ P := by
    have hMA : M = repeatedCells P (R-1) ++ completedChain (2*m-2) := by
      simpa only [M,P,hR',show 2*m-1-1=2*m-2 by omega] using cells_pair (2*m-1) (R-1)
    rw [hMA,List.append_assoc]
    rfl
  have hN : N (M ++ completedChain (2*m-1)) = 1 := by
    rw [hsplit]
    dsimp only [N]
    rw [cellNormalization_append,repeatedCells_normalization,← pow_succ',hR']
    exact public_pair_return m hm
  have hB : N (completedChain (2*m-1)) = B := by
    dsimp only [N]
    rw [completedChain_normalization n _ _ (by omega)]
    dsimp [G,B,rho,n]
    rw [g_max m (by omega)]
  rw [show N (M ++ completedChain (2*m-1)) = N (completedChain (2*m-1)) * N M
      from cellNormalization_append n _ M _,hB] at hN
  change N M=B⁻¹
  calc N M = B⁻¹ * (B * N M) := by group
    _ = B⁻¹ := by rw [hN,mul_one]

theorem public_cap (m : ℕ) (hm : 6≤m) : PaidMotif.HasPaidCap m (GeneralAlt.publicReturn m) 2 :=
  cap_two m (by omega) _ (publicRadius_ge m (by omega)) (public_pair_return m hm)

theorem general_lower (m : ℕ) (hm : 6≤m)
    (w : Almanac.Word (3*m+1)) (hw : Almanac.IsSuperpermutation (3*m+1) w) :
    SuperpermutationLowerBound.ChainReturns.bound (3*m+1)
      (PaidMotif.priceP (2*m-1) (GeneralAlt.publicReturn m) 2)
      (PaidMotif.priceT (2*m-1) (GeneralAlt.publicReturn m) 2) ≤ w.length :=
  PaidMotif.actual_paid_word m _ 2 (by omega) (publicRadius_ge m (by omega))
    (by omega) (GeneralAlt.public_both m (by omega)) (public_cap m hm) w hw

#print axioms public_cap
#print axioms general_lower
end PaidActual523
