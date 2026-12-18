import Transport537
import TransportOdd544
import Pure23538
import Rates514
import Price506
namespace PriceOdd544
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000
open Return514 Rates514 LocalRates510 Join471.Trace471 FixedHeld447 Literal470 Defect464 Pack474 Run507 Price506 Parse503

def period (g : Nat) := if g=5 then 30 else ActualPeriod511.period g

theorem period_lower (g : Nat) (hg : 5≤g) : 11≤period g := by
  by_cases he : g=5
  · simp [period,he]
  · simpa [period,he] using Return514.larger_than_ten g (by omega)

theorem return_data (g : Nat) (hg : 5≤g) :
    Transport511.ReturnData g (period g) (g*(2*g+1)) (3*g) := by
  by_cases he : g=5
  · subst g
    exact Actual514.of_main 5 30 (by decide) (by decide) PeriodTable464.period5
  · simpa [period,he] using Return514.returnData g (by omega)

def cap (g : Nat) := if g=5 then 8 else if g=7 then 4 else g*(2*g+1)

theorem controls (g : Nat) (hg : 5≤g) (hCore : LiteralY531.ScalarHit g) (hHit : Mixed535.Hit g (period g))
    {α : Type} (held : α) {p : List α} {raw : List Nat}
    (hp : p.length=3*g+1) (hn : (rows held p raw).Nodup) :
    Controls509.Controls g (period g) (cap g) raw := by
  have hr := period_lower g hg
  by_cases he : g=5
  · subst g
    change Controls509.Controls 5 30 (6+2) raw
    apply TransportOdd544.transfer (by decide) (by decide) (return_data 5 (by decide)) hCore held hp hn
    intro hno hfactor
    apply Pure538.no_six hp hno
    exact (show repeated (CropTable465.gapWord 5 30 (PeriodTable464.X 5)) 6 <:+:
      repeated (CropTable465.gapWord 5 30 (PeriodTable464.X 5)) 6 ++ [0] from
        ⟨[],[0],rfl⟩).trans hfactor
  · by_cases h7 : g=7
    · subst g
      change Controls509.Controls 7 85 (2+2) raw
      apply TransportOdd544.transfer (by decide) (by decide) (return_data 7 (by decide)) hCore held hp hn
      intro hno hfactor
      apply Pure23538.no_two hp hno
      exact (show repeated (CropTable465.gapWord 7 85 (PeriodTable464.X 7)) 2 <:+:
        repeated (CropTable465.gapWord 7 85 (PeriodTable464.X 7)) 2 ++ [0] from
          ⟨[],[0],rfl⟩).trans hfactor
    · simpa [cap,he,h7] using Transport537.transfer (by omega) (by omega) (return_data g hg) hCore hHit held hp hn

def R (g : Nat) := period g-1
def M (g : Nat) : ℤ := ((cap g:Nat):ℤ)+1
def s (g : Nat) := Rates514.tariff (g:ℤ) (M g) (R g)

theorem pos (g : Nat) (hg : 5≤g) :
    1≤M g ∧ 10≤(R g:ℤ) ∧ 2≤M g*((R g:ℤ)-9) := by
  have hr := period_lower g hg
  have ha : 5 ≤ g*(2*g+1) :=
    le_trans hg (Nat.le_mul_of_pos_right _ (by omega))
  have hM : 2≤M g := by unfold M cap; split_ifs <;> omega
  have hR : 10≤(R g:ℤ) := by unfold R; omega
  exact ⟨by omega,hR,by nlinarith [mul_nonneg (show 0≤M g-2 by omega) (show 0≤(R g:ℤ)-10 by omega)]⟩

theorem positive_price (g : Nat) (hg : 5≤g) (hCore : LiteralY531.ScalarHit g) (hHit : Mixed535.Hit g (period g)) {α : Type} {p q : List α} {u v : α}
    (x : Nat) (xs : List Nat) (t : Nat) (extra : List Nat)
    (hx : 0<x) (hp : p.length=3*g+1) (hq : q.length=3*g+1)
    (hn : (rows u p (render g (x::xs) t ++ [0])).Nodup)
    (he : (rows v q (render g (x::xs) t ++ extra)).Nodup)
    (hex : ∃ e z, e≤2 ∧ extra=List.replicate (3*g-3) 0 ++ e::z) :
    (s g).T*(2*(s g).c*((x:ℤ)+xs.sum+t+((x::xs).length:ℤ))-
      2*(s g).q*((x::xs).length:ℤ)) ≤ (s g).cap := by
  obtain ⟨hc,ht,hxs,hd⟩ := positive_geometry g x xs t extra (by omega) hx hp hq hn he hex
  obtain ⟨ys,N,d,hraw,hpack,hK,hgap⟩ :=
    packed_input g x xs t (by unfold P; have h := Nat.le_mul_of_pos_right (g+2) (by omega : 0 < g); nlinarith) hc ht hxs hd rfl hn
  have hh : R g+1=period g := by unfold R; have := period_lower g hg; omega
  have hctrl := controls g hg hCore hHit u hp hn
  rw [←hh] at hctrl
  have hR : 7≤R g := by have := period_lower g hg; unfold R; omega
  have hz := Controls509.budget g (R g) (cap g) (by omega) hR _ ys hctrl hraw hpack
  obtain ⟨hM,hR',hpay⟩ := pos g hg
  have hT : 1≤T (M g) (R g) := by unfold T; nlinarith [mul_nonneg (show 0≤M g-1 by omega) (show 0≤(R g:ℤ)-10 by omega)]
  have hK' : ((x::xs).length:ℤ)+1≤2*N+1 := by exact_mod_cast hK
  have hf : H (g:ℤ) = ((g*(2*g+1)+g-2:Nat):ℤ) := by
    have hge : 2≤g*(2*g+1)+g := by
      have : g≤g*(2*g+1) := Nat.le_mul_of_pos_right _ (by omega)
      omega
    rw [Nat.cast_sub hge]
    push_cast
    unfold H
    ring
  have hF : F (g:ℤ) = ((g*(2*g+1)-g+2:Nat):ℤ) := by
    rw [Nat.cast_add,Nat.cast_sub (Nat.le_mul_of_pos_right _ (by omega))]
    push_cast
    unfold F
    ring
  have hgapZ : 2*(((x::xs).sum:ℤ)+t+((x::xs).length:ℤ)+1) ≤
      (H (g:ℤ))*(((x::xs).length:ℤ)+1)+F (g:ℤ)-2*d := by
    rw [hf,hF]
    have hhZ : 2*(((x::xs).sum:ℤ)+t+((x::xs).length:ℤ)+1)+2*d ≤
        ((g*(2*g+1)+g-2:Nat):ℤ)*(((x::xs).length:ℤ)+1)+((g*(2*g+1)-g+2:Nat):ℤ) := by
      exact_mod_cast hgap
    omega
  simpa only [s,tariff,List.sum_cons,Nat.cast_add,add_assoc] using
    Rates514.price (g:ℤ) (M g) (R g) N d (((x::xs).sum:ℤ)+t) ((x::xs).length:ℤ)
      hM hT hK' (by simpa [M,T,B] using hz) (by simpa only [add_assoc] using hgapZ)

theorem all_price (g : Nat) (hg : 5≤g) (hCore : LiteralY531.ScalarHit g) (hHit : Mixed535.Hit g (period g)) {α : Type} {a b : α} (xs : List Nat) (t : Nat) (extra : List Nat)
    (p q : List α) (hp : p.length=3*g+1) (hq : q.length=3*g+1)
    (hn : (rows a p (render g xs t ++ [0])).Nodup)
    (he : (rows b q (render g xs t ++ extra)).Nodup)
    (hex : ∃ e z, e≤2 ∧ extra=List.replicate (3*g-3) 0 ++ e::z) :
    (s g).T*(2*(s g).c*((xs.sum:ℤ)+t+(xs.length:ℤ))-2*(s g).q*(xs.length:ℤ)) ≤ (s g).cap := by
  obtain ⟨hA,hR,hPay⟩ := pos g hg
  have hr := (rate_data (g:ℤ) (M g) (R g) (by omega) hA hR hPay).1
  change RatesLocal (s g) at hr
  have hT : 0≤T (M g) (R g) := le_of_lt hr.1
  induction xs generalizing p q with
  | nil =>
    have h1 := noRepeat_of_trace a p _ hn
    have ht : t < P g := pure_trailing g t (by omega) hp h1 (a:=[]) (by simp [render])
    have htZ : (t:ℤ)+1 ≤ (g:ℤ)*(2*(g:ℤ)+1) := by exact_mod_cast (Nat.succ_le_of_lt ht)
    have hB : 0≤B (M g) (R g) := by unfold B; positivity
    simp only [s,tariff,Rates514.C,run,Q,H,F,List.sum_nil,List.length_nil,Nat.cast_zero,zero_add,add_zero,mul_zero,sub_zero]
    nlinarith only [mul_nonneg hT hB,
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left htZ hT) hT]
  | cons x xs ih =>
    by_cases hx : x=0
    · subst x
      have h1 : (rows a p (shortWord (3*g) ++ (render g xs t ++ [0]))).Nodup := by
        simpa [render,Pack474.gap,lrep,repeated,List.append_assoc] using hn
      have h2 : (rows b q (shortWord (3*g) ++ (render g xs t ++ extra))).Nodup := by
        simpa [render,Pack474.gap,lrep,repeated,List.append_assoc] using he
      have hh := ih _ _ ((walk_len _ _).trans hp) ((walk_len _ _).trans hq)
        (rows_suffix _ _ _ _ h1) (rows_suffix _ _ _ _ h2)
      have hqC : (s g).c≤(s g).q := by
        change Rates514.C (M g) (R g) ≤ Q (g:ℤ) (M g) (R g)
        have hH : 58≤H (g:ℤ) := by unfold H; nlinarith [sq_nonneg ((g:ℤ)-5)]
        have hTA : M g ≤ T (M g) (R g) := by unfold T; nlinarith [mul_nonneg (show 0≤M g-1 by omega) (show 0≤(R g:ℤ)-2 by omega)]
        unfold Rates514.C Q
        nlinarith only [hT,hTA,mul_nonneg (sub_nonneg.mpr hH) hT]
      simp only [List.sum_cons,zero_add,List.length_cons,Nat.cast_add,Nat.cast_one]
      exact le_trans (by nlinarith only [mul_nonneg (show 0≤(s g).T from hT) (sub_nonneg.mpr hqC)]) hh
    · have hh := positive_price g hg hCore hHit x xs t extra (by omega) hp hq hn he hex
      simpa only [List.sum_cons,Nat.cast_add,add_assoc] using hh

#print axioms all_price
#print axioms positive_price
end PriceOdd544
