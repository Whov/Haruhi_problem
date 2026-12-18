import PriceFamily544
import LowerBounds.SBridgeTheoremC
import LowerBounds.SModel
import Chain509
namespace GeneralFamily544
open SuperpermLowerBounds Window489 Stream495 Macro496 Well498 Pair497 Window482 Grammar483 Cuts484
open Join471.Trace471 FixedHeld447 Literal470 Parse503 Cap504 Defect464 Pack474 Price506 Run507
open LocalRates510 SuperpermutationBounds PriceFamily544 Rates514
theorem chainBudget {n : Nat} (hn : 6 ≤ n) {L : pieces} (h : S.IsWChain n L)
    (hne : L ≠ []) {s : Tariff} {b : ℤ} (hsn : s.n = n)
    (hs : RatesLocal s) (ss : Small s) (hf : Window509.Fits s b)
    (hc : ∀ (ms : List Macro) (tail : Nat), raw (by omega) h =
        expandMacroList ms ++ List.replicate tail (0,4) → RunCap s (ms.map token)) :
    2*s.q*((S.wdef n L).length:ℤ)+2*s.q*(s.n-4) -
      (s.q*(s.n-3)-s.c)*((S.wdef n L).sum:ℤ) ≤ s.q*b := by
  obtain ⟨ms,tail,he,ht,hw⟩ := well_of_chain hn h hne hsn
  let fin : Token := ⟨tail,deficit n L (L.length-1),4⟩
  have hv : fin.valid s := by
    change (tail:ℤ) ≤ s.n-3 ∧ 0 ≤ ((deficit n L (L.length-1)):ℤ)
    omega
  have hp := LocalRates510.window_local hs ss hf (ms.map token) [fin] hw (hc ms tail he)
    (by simp) (by simpa using hv)
  obtain ⟨hl,hd⟩ := Chain508.counts (by omega) h hne ms tail he
  change steps (ms.map token ++ [fin]) = _ at hl
  change deficits (ms.map token ++ [fin]) = _ at hd
  rwa [hl,hd] at hp


theorem runCap {n : Nat} {L : pieces} (hn : 3 ≤ n) (h : S.IsWChain n L)
    {s : Tariff} (hs : 0 ≤ s.run) (ms : List Macro) (tail : Nat)
    (he : raw hn h = expandMacroList ms ++ List.replicate tail (0,4))
    (hr : ∀ pre ks next post, raw hn h =
        expandMacroList (pre++ks++next::post) ++ List.replicate tail (0,4) →
        (∀ x ∈ ks++[next], Binary s (token x)) →
        ((ks++[next]).map fun x => (token x).score s).sum ≤ s.run) :
    RunCap s (ms.map token) := by
  intro a r b hh hb
  rw [List.append_assoc] at hh
  obtain ⟨as,rest,hm,_,hrest⟩ := List.map_eq_append_iff.mp hh
  obtain ⟨rs,bs,heq,hmap,_⟩ := List.map_eq_append_iff.mp hrest
  subst rest
  subst ms
  subst r
  by_cases hnrs : rs = []
  · simpa [hnrs] using hs
  rw [← List.dropLast_append_getLast hnrs] at he ⊢
  rw [List.map_map]
  apply hr as rs.dropLast (rs.getLast hnrs) bs
  · simpa only [List.append_assoc,List.singleton_append] using he
  · rw [List.dropLast_append_getLast hnrs]
    exact fun x hx => hb _ (List.mem_map_of_mem hx)



theorem s_data (g : Nat) (hg : 5≤g) :
    RatesLocal (s g) ∧ Grammar483.Small (s g) ∧ Window509.Fits (s g) (8*(3*(g:ℤ)+2)-14) := by
  obtain ⟨hA,hR,hPay⟩ := pos g hg
  exact rate_data (g:ℤ) (M g) (R g) (by omega) hA hR hPay

theorem runAll (g : Nat) (hg : 5≤g) (hCore : LiteralY531.ScalarHit g) (hHit : Family538.Hit g (period g)) {L : pieces} (h : S.IsWChain (3*g+2) L) (hne : L ≠ [])
    (pre ms : List Macro) (next : Macro) (post : List Macro) (tail : Nat)
    (eq : raw (by omega) h = expandMacroList (pre++ms++next::post) ++ List.replicate tail (0,4))
    (hb : ∀ x ∈ ms++[next], x.2.1 = 2 ∧ x.2.2 = 4 ∧ (x.1 = 3*g-2 ∨ x.1 = 3*g-3)) :
    ((ms++[next]).map (fun x => (token x).score (s g))).sum ≤ (s g).run := by
  have htr := traces (g:=g) (by omega) h hne pre ms next post tail eq hb
  have hc := parsed_counts g ms
  cases hh : Parse503.parse (Run507.bits g ms) with
  | mk xs t =>
    rw [hh] at htr hc
    obtain ⟨p,q,a,b,extra,hp,hq,h1,h2,he⟩ := htr
    have hrun := all_price g hg hCore hHit xs t extra p q hp hq h1 h2 he
    have hm := sum_binary (s:=s g) (g:=g) (by rfl) (by omega) ms
      (fun x hx => let hx' := hb x (List.mem_append_left _ hx); ⟨hx'.1,hx'.2.2⟩)
    have hr : (ms.map (fun x => (token x).score (s g))).sum ≤ (s g).cap := by
      rw [hm,hc.1,hc.2]
      simpa only [Nat.cast_add] using hrun
    have hT : 0≤(s g).T := le_of_lt (s_data g hg).1.1
    have hQ : 0≤(s g).q := (s_data g hg).1.2.1
    have hn := hb next (by simp)
    have hnext : (token next).score (s g) ≤ (s g).T*(2*(s g).c) := by
      have h2 : (↑(3*g-2) : ℤ) = 3*(g:ℤ)-2 := by omega
      have h3 : (↑(3*g-3) : ℤ) = 3*(g:ℤ)-3 := by omega
      have hsn : (s g).n = 3*(g:ℤ)+2 := rfl
      rcases hn.2.2 with h|h
      · norm_num [Token.score,token,Escape460.price,hn.1,h,h2,hsn]
        try nlinarith only
      · norm_num [Token.score,token,Escape460.price,hn.1,h,h3,hsn]
        nlinarith only [mul_nonneg hT hQ]
    simp only [List.map_append,List.map_cons,List.map_nil,List.sum_append,List.sum_cons,List.sum_nil,add_zero,Tariff.run]
    omega

theorem capAll (g : Nat) (hg : 5≤g) (hCore : LiteralY531.ScalarHit g) (hHit : Family538.Hit g (period g)) {L : pieces} (h : S.IsWChain (3*g+2) L) (hne : L ≠ [])
    (ms : List Macro) (tail : Nat)
    (he : raw (by omega) h = expandMacroList ms ++ List.replicate tail (0,4)) :
    RunCap (s g) (ms.map token) := by
  apply runCap _ h (s_data g hg).1.2.2.1 ms tail he
  intro pre ks next post eq hb
  apply runAll g hg hCore hHit h hne pre ks next post tail eq
  intro x hx
  have hh := hb x hx
  simp only [Binary,token,s,tariff,card] at hh
  omega

def cn (g : Nat) := (s g).c.toNat
def qn (g : Nat) := (s g).q.toNat
def bn (g : Nat) := qn g*(8*(3*g+2)-14)

theorem cast_c (g : Nat) (hg : 5≤g) : (cn g:ℤ) = (s g).c :=
  Int.toNat_of_nonneg (s_data g hg).2.1.2.1

theorem cast_q (g : Nat) (hg : 5≤g) : (qn g:ℤ) = (s g).q :=
  Int.toNat_of_nonneg (s_data g hg).1.2.1

theorem window (g : Nat) (hg : 5≤g) (hCore : LiteralY531.ScalarHit g) (hHit : Family538.Hit g (period g)) : S.WStatement (3*g+2) (cn g) (bn g) (qn g) := by
  intro L h hw
  have hne : L ≠ [] := by
    intro he
    subst L
    obtain ⟨⟨a,t,he,_⟩,_,_⟩ := hw
    simp [S.wdef] at he
  have hd := s_data g hg
  have hp := chainBudget (by omega) h hne (show (s g).n = ((3*g+2:Nat):ℤ) by push_cast; rfl)
    hd.1 hd.2.1 hd.2.2 (capAll g hg hCore hHit h hne)
  unfold ChainC.WindowBound
  apply Int.ofNat_le.mp
  simp only [bn,Nat.cast_add,Nat.cast_mul,cast_c g hg,cast_q g hg]
  have hcast : ((8*(3*g+2)-14:Nat):ℤ) = 8*(3*(g:ℤ)+2)-14 := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  rw [hcast]
  have hsn : (s g).n = 3*(g:ℤ)+2 := rfl
  rw [hsn] at hp
  push_cast at *
  have ha : ((3*g-2:Nat):ℤ)=3*(g:ℤ)-2 := by omega
  have hb : ((3*g-1:Nat):ℤ)=3*(g:ℤ)-1 := by omega
  rw [ha,hb]
  nlinarith only [hp]

theorem conditional_bound (g : Nat) (hg : 5≤g) (hCore : LiteralY531.ScalarHit g) (hHit : Family538.Hit g (period g))
    (hC : ConditionsC (3*g+2) (cn g) (bn g) (qn g))
    (w : List (Fin (3*g+2))) (hw : Covers w) :
    boundC (3*g+2) (cn g) (bn g) (qn g) ≤ w.length :=
  covers_length_ge_boundC_of_model (by omega) hC (modelStatement_of_wstatement (window g hg hCore hHit)) w hw

theorem small_c (g : Nat) (hg : 5≤g) : cn g≤qn g := by
  apply Int.ofNat_le.mp
  rw [cast_c g hg,cast_q g hg]
  change Rates514.C (M g) (R g)≤Q (g:ℤ) (M g) (R g)
  obtain ⟨hA,hR,hpay⟩ := pos g hg
  have ht : 0≤T (M g) (R g) := le_of_lt (s_data g hg).1.1
  have hH : 58≤H (g:ℤ) := by unfold H; nlinarith [sq_nonneg ((g:ℤ)-5)]
  have hTA : M g≤T (M g) (R g) := by unfold T; nlinarith [mul_nonneg (show 0≤M g-1 by omega) (show 0≤(R g:ℤ)-2 by omega)]
  unfold Rates514.C Q
  nlinarith only [ht,hTA,mul_nonneg (sub_nonneg.mpr hH) ht]

theorem conditions_general (n c q : Nat) (hn : 17≤n) (hc : c≤q) (hq : 0<q) :
    ConditionsC n c (q*(8*n-14)) q := by
  have h1 : (8*n-14)+n ≤ n*(n-5) := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [show 8*(17+k)-14=8*k+122 by omega,show 17+k-5=k+12 by omega]
    nlinarith
  have h2 : (8*n-14)+4+2*n ≤ 4*(n-3)+(n-6)*(n-2) := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [show 8*(17+k)-14=8*k+122 by omega,show 17+k-3=k+14 by omega,
      show 17+k-6=k+11 by omega,show 17+k-2=k+15 by omega]
    nlinarith
  have h3 : 2*(n-2)+(8*n-14)+(n-1) ≤ n*n-4*n+1 := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [show 8*(17+k)-14=8*k+122 by omega,show 17+k-2=k+15 by omega,
      show 17+k-1=k+16 by omega]
    have he : (17+k)*(17+k)-4*(17+k) = k*k+30*k+221 := by
      apply Nat.sub_eq_of_eq_add
      ring
    rw [he]
    nlinarith
  have h4 : q*(n-6) ≤ q*(n-5)-c := by
    rw [show n-5=(n-6)+1 by omega,Nat.mul_add,Nat.mul_one]
    omega
  constructor
  · exact hq
  · calc
      q*(8*n-14)+c*n ≤ q*(8*n-14)+q*n := by gcongr
      _ = q*((8*n-14)+n) := by ring
      _ ≤ q*(n*(n-5)) := Nat.mul_le_mul_left _ h1
      _ = _ := by ring
  · calc
      q*(8*n-14)+4*c+2*q*n ≤ q*(8*n-14)+4*q+2*q*n := by gcongr
      _ = q*((8*n-14)+4+2*n) := by ring
      _ ≤ q*(4*(n-3)+(n-6)*(n-2)) := Nat.mul_le_mul_left _ h2
      _ = 4*q*(n-3)+(q*(n-6))*(n-2) := by ring
      _ ≤ _ := by gcongr
  · calc
      2*q*(n-2)+q*(8*n-14)+c*(n-1) ≤ 2*q*(n-2)+q*(8*n-14)+q*(n-1) := by gcongr
      _ = q*(2*(n-2)+(8*n-14)+(n-1)) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ h3

theorem general_bound (g : Nat) (hg : 5≤g) (hCore : LiteralY531.ScalarHit g) (hHit : Family538.Hit g (period g))
    (w : List (Fin (3*g+2))) (hw : Covers w) :
    boundC (3*g+2) (cn g) (bn g) (qn g) ≤ w.length := by
  apply conditional_bound g hg hCore hHit _ w hw
  apply conditions_general (3*g+2) (cn g) (qn g) (by omega) (small_c g hg)
  have h := Tariff509.symbolic (g:ℤ) (M g) (R g) (by omega)
    (pos g hg).1 (pos g hg).2.1 (pos g hg).2.2
  have hq : 0<(s g).q := h.2.1
  exact_mod_cast ((cast_q g hg).symm ▸ hq)

#print axioms general_bound
#print axioms conditional_bound
#print axioms capAll
end GeneralFamily544
