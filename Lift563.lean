import UniformX560
import UniformY560
import Density563
import Cuts562
import GapProof562
import LedgerHelpers560

namespace SuperpermutationLowerBound.Refinement.Lift563
open Return562 Cuts562 ChainReturns LiteralHelpers560 LedgerHelpers560
open Chart558
set_option maxHeartbeats 3000000

def _root_.SuperpermutationLowerBound.Refinement.Return562.Size.b3 (S : Size) := S.d+S.e-1
def _root_.SuperpermutationLowerBound.Refinement.Return562.Size.cap3 (S : Size) := 2*S.d

theorem e_le_d (S : Size) : S.e<S.d := by
  have hp : 3≤CycleArithmetic560.L S.h := by have := S.pos; unfold CycleArithmetic560.L;omega
  have h : 3*CycleArithmetic560.M S.h ≤ S.d := by
    unfold Size.d CycleArithmetic560.period
    exact Nat.mul_le_mul_right _ hp
  have hm : 0<CycleArithmetic560.M S.h := by unfold CycleArithmetic560.M; omega
  have hd := S.d_ge
  unfold Size.e CycleArithmetic560.exp
  change (S.d-1)/2+CycleArithmetic560.M S.h<S.d
  omega

theorem sep_margin (S : Size) : S.cap3+2≤2*S.b3 := by
  have he := S.e_ge
  unfold Size.cap3 Size.b3
  omega

theorem tile0 (S : Size) : Chart558.bare S.g [0] = S.Ecells := by
  simp [Chart558.bare,tile,chain,expand,Size.Ecells,Size.u,Size.v,onePeriod,
    completedPair,completedChain]

theorem tile1 (S : Size) : Chart558.bare S.g [1] = S.Xcells := by
  simp [Chart558.bare,tile,chain,expand,Size.Xcells,Size.u,Size.v,onePeriod,
    completedPair,completedChain]

theorem tile2 (S : Size) : Chart558.bare S.g [2] = S.Ycells := by
  simp [Chart558.bare,tile,chain,expand,Size.Ycells,Size.u,Size.v,onePeriod,
    completedPair,completedChain]

theorem many (S : Size) (k : Nat) :
    Chart558.bare S.g (GapProof562.E k)=repeatedCells S.Ecells k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change Chart558.bare S.g ([0]++GapProof562.E k)=S.Ecells++repeatedCells S.Ecells k
    rw [bare_append,tile0,ih]

theorem bareX (S : Size) : Chart558.bare S.g (GapProof562.X S.e)=WX S := by
  simp only [GapProof562.X,bare_append,many,tile1,WX]
theorem bareY (S : Size) : Chart558.bare S.g (GapProof562.Y S.e)=WY S := by
  simp only [GapProof562.Y,bare_append,many,tile2,WY]

theorem actualE (S : Size) {hk : 7≤S.x+8} {p : OverlapPath (S.x+8)}
    {hp : IsBlockAligned p} (seg : BlockAlignedLightSegment hk p hp) :
    ¬CellFactor (S.x+5) (repeatedCells S.Ecells S.d) seg.deficitString := by
  have e : S.n-2=S.x+5 := by unfold Size.n;omega
  rw [←e]
  exact actual_periodic_pair_avoidance S.n (by unfold Size.n;omega) p hp seg S.u S.v S.d
    (by have := S.u_ge;omega) (by have := S.v_ge;omega) (by have := S.d_ge;omega) (full S)

def tag (S : Size) (c : Chunk) : Nat := (label S.g c).val

theorem tag_bound (S : Size) (c : Chunk) (h : cheap S.g c=true) : tag S c≤2 := by
  have e : label S.g c≠3 := by simpa [cheap] using h
  have hn : tag S c<4 := (label S.g c).isLt
  by_contra! he
  apply e
  apply Fin.ext
  change tag S c=3
  omega

theorem hit_of_labels (S : Size) {hk : 7≤S.x+8} {p : OverlapPath (S.x+8)}
    {hp : IsBlockAligned p} (seg : BlockAlignedLightSegment hk p hp)
    {ls : List ℕ} (real : RealizesChains (S.x+5) ls seg.deficitString)
    {trunk lmid : List Chunk} {f l : Chunk}
    (flat : ((trunk++[f,l]).map Chunk.chains).flatten=ls)
    (hf : lmid <:+: trunk) (cheap_all : ∀ c∈lmid, cheap S.g c=true)
    (w : List Nat) (hw : w <:+: lmid.map (tag S)) :
    CellFactor (S.x+5) (Chart558.bare S.g w) seg.deficitString := by
  obtain ⟨p₁,p₂,hs⟩ := hw
  have hm : lmid.map (tag S)=p₁++(w++p₂) := by simpa [List.append_assoc] using hs.symm
  obtain ⟨u,rest,he,h₁,h₂⟩ := List.map_eq_append_iff.mp hm
  obtain ⟨v,z,he',hv,hz⟩ := List.map_eq_append_iff.mp h₂
  have eq : lmid=u++v++z := by rw [he,he'];simp [List.append_assoc]
  have hf' : v <:+: trunk := (show v <:+: lmid from ⟨u,z,eq.symm⟩).trans hf
  have hcheap : ∀ c∈v,label S.g c≠3 := by
    intro c hc
    have cc := cheap_all c (by simp [eq,hc])
    simpa [cheap] using cc
  obtain ⟨bit,hbit⟩ := Boundary559.boundary_factor real flat rfl hf'
  rw [cells_render S.g v hcheap,show v.map (fun c => (label S.g c).val)=w from hv] at hbit
  obtain ⟨pre,post,hh⟩ := hbit
  exact (cellFactor_of_mark_factor (by omega : 3≤S.x+5)
      (show Chart558.bare S.g w++[bit]=[]++Chart558.bare S.g w++[bit] by simp)).trans
      hh

theorem firstRegular (S : Size) (b : Nat) (hb : b=1 ∨ b=2) :
    ∃ rest, Chart558.bare S.g [b] = false::rest := by
  rcases hb with rfl|rfl
  · rw [tile1]
    have z : S.u-1-1=(S.u-2-1)+1 := by
      have hg : 7≤S.g := by unfold Size.g; have := S.pos;omega
      have hq : S.g≤S.g*(2*S.g+1) := by
        simpa using Nat.mul_le_mul_left S.g (show 1≤2*S.g+1 by omega)
      unfold Size.u onePeriod
      omega
    simp [Size.Xcells,completedPair,completedChain,z,List.replicate_succ]
  · rw [tile2]
    have z : S.u-1=(S.u-2)+1 := by have := S.u_ge;omega
    simp [Size.Ycells,completedPair,completedChain,z,List.replicate_succ]

theorem actualMax (S : Size) {hk : 7≤S.x+8} {p : OverlapPath (S.x+8)}
    {hp : IsBlockAligned p} (seg : BlockAlignedLightSegment hk p hp)
    (a b : Nat) (ha : a=1 ∨ a=2) (hb : b=1 ∨ b=2) :
    ¬ CellFactor (S.x+5) (Chart558.bare S.g ([a]++GapProof562.E (S.d-1)++[b]))
      seg.deficitString := by
  obtain ⟨rest,hr⟩ := firstRegular S b hb
  simp only [bare_append,many,hr]
  intro hit
  let mid := Chart558.bare S.g [a]++repeatedCells S.Ecells (S.d-1)
  have f : CellFactor (S.x+5) (mid++[false]) seg.deficitString := by
    obtain ⟨pre,post,h⟩ := hit
    exact (cellFactor_of_mark_factor (by omega : 3≤S.x+5)
      (show mid++false::rest=[]++(mid++[false])++rest by simp [List.append_assoc])).trans (by simpa only [mid,List.append_assoc] using h)
  have hn : 7≤S.n := by unfold Size.n;omega
  have hu := S.u_ge
  have hv := S.v_ge
  have hd := S.d_ge
  rcases ha with rfl|rfl
  · have hx := UniformX560.exclude hn seg S.u S.v S.d hu (by omega) (by omega) (full S)
    exact hx (by simpa only [mid,tile1,Size.Xcells,Size.Ecells,show S.n-2=S.x+5 by unfold Size.n;omega] using f)
  · have hper : S.G^(S.u+1)=1 := by rw [pow_succ,G_before_return,inv_mul_cancel]
    have hy := UniformY560.exclude (x:=S.x) (by have := S.eq;have := S.pos;omega) seg S.u S.v S.d hu (by omega) (by omega) hper (full S)
    exact hy (by simpa only [mid,tile2,Size.Ycells,Size.Ecells] using f)

theorem localPrice (S : Size) {hk : 7≤S.x+8} {p : OverlapPath (S.x+8)}
    {hp : IsBlockAligned p} (seg : BlockAlignedLightSegment hk p hp)
    {ls : List ℕ} (real : RealizesChains (S.x+5) ls seg.deficitString)
    {trunk mid : List Chunk} {f l : Chunk}
    (flat : ((trunk++[f,l]).map Chunk.chains).flatten=ls)
    (hf : mid <:+: trunk) (cheap_all : ∀ c∈mid,cheap S.g c=true) :
    2*mid.length≤S.b3*losses S.g mid+S.cap3 := by
  let w := mid.map (tag S)
  have hgood : ∀ t∈w,t≤2 := by
    intro t ht
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp ht
    exact tag_bound S z (cheap_all z hz)
  have av : GapProof562.Avoid S.d S.e w := by
    refine ⟨?_,?_,?_⟩
    · intro hf'
      have q := hit_of_labels S seg real flat hf cheap_all _ hf'
      rw [many] at q
      exact actualE S seg q
    · intro hf'
      have q := hit_of_labels S seg real flat hf cheap_all _ hf'
      rw [bareX] at q
      exact actualX S seg q
    · intro hf'
      have q := hit_of_labels S seg real flat hf cheap_all _ hf'
      rw [bareY] at q
      exact actualY S seg q
  have nm : Density563.NoInteriorMax S.d w := by
    intro a b ha hb hit
    exact actualMax S seg a b ha hb (hit_of_labels S seg real flat hf cheap_all _ hit)
  have hh := Density563.price S.d S.e (by have := S.d_ge;omega)
    (by have := S.e_ge;omega) (e_le_d S) w hgood av nm
  have hEq : GapProof562.score w=losses S.g mid := by
    unfold GapProof562.score losses w
    rw [List.map_map]
    congr 1
    apply List.map_eq_map_iff.mpr
    intro c hc
    have z := tag_bound S c (cheap_all c hc)
    rw [←price_eq S.g (by unfold Size.g;have := S.pos;omega) c (cheap_all c hc)]
    change (if tag S c=0 then 0 else 1) = _
    unfold Price558.loss
    have e : ¬ (label S.g c).val=3 := by dsimp [tag] at z; omega
    simp [tag,e]
  simpa only [show w.length=mid.length by simp [w],hEq,Size.cap3,Size.b3] using hh

#print axioms localPrice
end SuperpermutationLowerBound.Refinement.Lift563
