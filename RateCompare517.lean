import Compare516
namespace RateCompare517

theorem param_range (g r : ℚ) (hg : 6 ≤ g) (hr : 10 ≤ r)
    (hrx : r ≤ (3*g+2)^2) :
    let n := 3*g+2
    let A := g*(2*g+1)+3*g+1
    let H := 2*g^2+2*g-2
    let T := A*r-1
    let t := H-1/r
    let u := H-A/T
    let D := n^2-4*n+1
    let P₀ := D-2*(n-1)/t
    let P₁ := D-2*(n-1)/u
    0<T ∧ T≤n^4 ∧ 1≤t ∧ t≤n^2 ∧ 1≤u ∧ u≤n^2 ∧
      0<P₀ ∧ P₀≤n^2 ∧ 0<P₁ ∧ P₁≤n^2 ∧ 8*n-14≤n^2 := by
  intro n A H T t u D P₀ P₁
  have hx : 20 ≤ n := by dsimp [n]; linarith
  have hxs : 0 ≤ n^2 := sq_nonneg _
  have hA : 1 ≤ A := by dsimp [A]; nlinarith [sq_nonneg g]
  have hAx : A ≤ n^2 := by dsimp [A,n]; nlinarith [sq_nonneg g]
  have hT₁ : A ≤ T := by
    dsimp [T]
    nlinarith only [hA,hr,mul_nonneg (show 0 ≤ A-1 by linarith) (show 0 ≤ r-10 by linarith)]
  have hT : 0<T := by linarith
  have hTx : T≤n^4 := by
    change A*r-1≤n^4
    have h := mul_le_mul hAx (show r≤n^2 from hrx) (show 0≤r by linarith) hxs
    nlinarith only [h]
  have hH : 2 ≤ H := by dsimp [H]; nlinarith [sq_nonneg g]
  have hHx : H≤n^2 := by dsimp [H,n]; nlinarith [sq_nonneg g]
  have hru : A/T≤1 := (div_le_one hT).2 hT₁
  have hrt : 1/r≤1 := (div_le_one (by linarith)).2 (by linarith)
  have hu : 1≤u := by dsimp [u]; linarith
  have ht : 1≤t := by dsimp [t]; linarith
  have hux : u≤n^2 := by
    dsimp [u]; linarith [show 0≤A/T from div_nonneg (by linarith) hT.le]
  have htx : t≤n^2 := by
    dsimp [t]; linarith [show 0≤1/r from div_nonneg (by norm_num) (by linarith)]
  have hPaux (a : ℚ) (ha : 1≤a) :
      0 < D-2*(n-1)/a ∧ D-2*(n-1)/a ≤ n^2 := by
    have hp : 0 < a := by linarith
    have hnonneg : 0≤2*(n-1) := by linarith
    have hm : 2*(n-1)/a ≤ 2*(n-1) := by
      apply (div_le_iff₀ hp).2
      nlinarith only [mul_nonneg hnonneg (show 0≤a-1 by linarith)]
    have hD : 2*(n-1)<D := by dsimp [D]; nlinarith only [hx,sq_nonneg (n-20)]
    exact ⟨by linarith only [hm,hD],by dsimp [D]; linarith [div_nonneg hnonneg hp.le]⟩
  obtain ⟨hP₀,hP₀x⟩ := hPaux t ht
  obtain ⟨hP₁,hP₁x⟩ := hPaux u hu
  exact ⟨hT,hTx,ht,htx,hu,hux,hP₀,hP₀x,hP₁,hP₁x,by nlinarith only [hx,sq_nonneg (n-20)]⟩

theorem denominator_gap (n r A H : ℚ) (hr : 0 < r) (hT : 0 < A*r-1)
    (ht : 0 < H-1/r) (hu : 0 < H-A/(A*r-1)) :
    let T := A*r-1
    let t := H-1/r
    let u := H-A/T
    let D := n^2-4*n+1
    (D-2*(n-1)/t)-(D-2*(n-1)/u)=2*(n-1)/(r*T*t*u) := by
  intro T t u D
  have hdiff : t-u = 1/(r*T) := by
    change (H-1/r)-(H-A/(A*r-1))=1/(r*(A*r-1))
    have hs : -1+r*A ≠ 0 := by rw [show -1+r*A=A*r-1 by ring]; exact hT.ne'
    field_simp [hr.ne',hT.ne'] <;> ring_nf <;> field_simp [hs] <;> ring
  calc
    _ = 2*(n-1)*(t-u)/(t*u) := by
      have htn : t≠0 := ht.ne'
      have hun : u≠0 := hu.ne'
      field_simp [htn,hun] <;> ring
    _ = _ := by rw [hdiff] <;> ring_nf <;> field_simp [hr.ne',hT.ne',ht.ne',hu.ne']

/-- Comparison of normalized old and new fractions for the actual tariff formulas. -/
theorem eventual (g : ℕ) (r : ℚ) (hg : 16≤g) (hr : 10≤r)
    (hrx : r≤(3*(g:ℚ)+2)^2) :
    let n : ℕ := 3*g+2
    let A : ℚ := (g:ℚ)*(2*(g:ℚ)+1)+3*(g:ℚ)+1
    let H : ℚ := 2*(g:ℚ)^2+2*(g:ℚ)-2
    let T := A*r-1
    let t := H-1/r
    let u := H-A/T
    let D := (n:ℚ)^2-4*(n:ℚ)+1
    let N := 2*((n-2:ℕ).factorial:ℚ)-2*((n:ℚ)-2)
    let b₀ := (4*(g:ℚ)*(2*(g:ℚ)+1)*r+6)/(r*t)
    ⌈(N-b₀)/(D-2*((n:ℚ)-1)/t)⌉+1 ≤
      ⌈(N-(8*(n:ℚ)-14))/(D-2*((n:ℚ)-1)/u)⌉ := by
  intro n A H T t u D N b₀
  have hgq : (6:ℚ)≤(g:ℚ) := by exact_mod_cast (show 6≤g by omega)
  have hgr : (0:ℚ)≤(g:ℚ) := by positivity
  have hnr : (n:ℚ)=3*(g:ℚ)+2 := by dsimp [n]; push_cast; rfl
  obtain ⟨hT,hTx,ht,htx,hu,hux,hP₀,hP₀x,hP₁,hP₁x,hb⟩ := param_range g r hgq hr hrx
  have htpos : 0<t := by change 0<H-1/r; linarith only [ht]
  have hupos : 0<u := by change 0<H-A/T; linarith only [hu]
  have hrpos : 0<r := by linarith
  have hb₀ : 0≤b₀ := by dsimp [b₀]; positivity
  have hd := denominator_gap (3*(g:ℚ)+2) r A H hrpos hT htpos hupos
  have hbig : 50≤n := by dsimp [n]; omega
  apply Compare516.eventual_ceiling n hbig r T t u (8*(n:ℚ)-14) b₀
  all_goals try simp only [D, hnr]
  all_goals
    first
    | exact hrpos
    | exact hT
    | exact htpos
    | exact hupos
    | exact hrx
    | exact hTx
    | exact htx
    | exact hux
    | exact hb
    | exact hb₀
    | exact hP₀
    | exact hP₁
    | exact hP₀x
    | exact hP₁x
    | simpa only [T,t,u] using hd

#print axioms denominator_gap
#print axioms eventual
#print axioms param_range
end RateCompare517
