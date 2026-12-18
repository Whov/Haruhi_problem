import Literal470
namespace Fast535
open Defect464 FixedHeld447 PeriodTable464 Literal470 CropTable465

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

inductive Prog where
  | lit (ds : List Nat)
  | seq (a b : Prog)
  | rep (a : Prog) (n : Nat)

def raw : Prog → List Nat
  | .lit a => a
  | .seq a b => raw a ++ raw b
  | .rep a k => repeated (raw a) k

def run : Prog → List Nat → List Nat
  | .lit ds, p => walk p ds
  | .seq a b, p => run b (run a p)
  | .rep a k, p => ((indexed (run a (List.range p.length)))^[k]) p

theorem correct (a : Prog) (p : List Nat) : run a p = walk p (raw a) := by
  induction a generalizing p with
  | lit ds => rfl
  | seq a b ha hb => simp only [run,raw,ha,hb,walk_app]
  | rep a k h =>
    simp only [run,raw,h,walk_repeated]
    exact (tab_iter _ p _ _ k rfl rfl).symm

theorem repeat_add (a : List Nat) (k l : ℕ) :
    repeated a (k+l) = repeated a k ++ repeated a l := by
  simp only [repeated,List.replicate_add,List.flatten_append]

theorem move_head (a b : List Nat) (k : ℕ) :
    repeated (a++b) (k+1) = a ++ (repeated (b++a) k ++ b) := by
  induction k with
  | zero => simp [repeated]
  | succ k ih =>
    rw [repeated_succ (a++b),ih,repeated_succ (b++a)]
    simp only [List.append_assoc]

def long (g : ℕ) : Prog := .lit (longWord (3*g))
def short (g : ℕ) : Prog := .lit (shortWord (3*g))
def aa (g : ℕ) : Prog := .seq (.rep (long g) (g*(2*g+1)-2)) (short g)
def bb (g : ℕ) : Prog := .seq (.rep (long g) (g-2)) (short g)
def ee (g : ℕ) : Prog := .seq (aa g) (bb g)
def x (g : ℕ) : Prog := .seq (.seq (.rep (long g) (g*(2*g+1)-3)) (short g)) (bb g)
def j (g r : ℕ) : Prog := .rep (ee g) (r-2)

theorem raw_ee (g : ℕ) : raw (ee g) = E g := rfl
theorem raw_x (g : ℕ) : raw (x g) = X g := by
  simp only [x,raw,bb,long,short,X,B,List.append_assoc]
theorem raw_j (g r : ℕ) : raw (j g r) = repeated (E g) (r-2) := by simp only [j,raw,raw_ee]
def lead (g k z : ℕ) : Prog := .seq (.rep (long g) k) (.lit (List.replicate z 0))
def rest (g k z : ℕ) : Prog :=
  .seq (.lit (List.replicate (3*g-2-z) 0))
    (.seq (.lit [2]) (.seq (.rep (long g) (g*(2*g+1)-3-k-1)) (.seq (short g) (.lit (B g)))))

theorem split_x (g k z : ℕ) (hk : k<g*(2*g+1)-3) (hz : z≤3*g-2) :
    raw (lead g k z) ++ raw (rest g k z) = X g := by
  simp only [lead,rest,long,short,raw,X,List.append_assoc]
  rw [←List.append_assoc (List.replicate z 0) (List.replicate (3*g-2-z) 0),
    ←List.replicate_add,show z+(3*g-2-z)=3*g-2 by omega]
  rw [←List.append_assoc (List.replicate (3*g-2) 0) [2]]
  change repeated (longWord (3*g)) k ++ (longWord (3*g) ++
      (repeated (longWord (3*g)) (g*(2*g+1)-3-k-1) ++ (shortWord (3*g) ++ B g))) = _
  rw [←List.append_assoc (longWord (3*g)) (repeated (longWord (3*g)) (g*(2*g+1)-3-k-1)),
    ←repeated_succ (longWord (3*g)),←List.append_assoc,←repeat_add]
  congr 2
  omega

def early (g : ℕ) : Prog := lead g (g/2-2) (3*g/2-1)
def late (g r : ℕ) : Prog :=
  .seq (.rep (.seq (x g) (j g r)) g) (lead g (g*(2*g+1)/2-2) (3*g/2-3))
def tailEarly (g : ℕ) : Prog := rest g (g/2-2) (3*g/2-1)
def tailLate (g : ℕ) : Prog := rest g (g*(2*g+1)/2-2) (3*g/2-3)
def Between (g r : ℕ) : Prog :=
  .seq (tailEarly g) (.seq (j g r)
    (.seq (.rep (.seq (x g) (j g r)) (g-1)) (lead g (g*(2*g+1)/2-2) (3*g/2-3))))

def Hit (g r : ℕ) : Prop :=
    run (early g) (List.range (3*g+1)) = (run (late g r) (List.range (3*g+1))).rotate 2


theorem rotation_lift {α : Type} (p : List α) (n : ℕ) (hp : p.length=n)
    (a b : List Nat) (i j : ℕ)
    (h : (walk (List.range n) a).rotate i = (walk (List.range n) b).rotate j) :
    (walk p a).rotate i = (walk p b).rotate j := by
  cases p with
  | nil =>
    rw [List.length_eq_zero_iff.mp (walk_len [] a),List.length_eq_zero_iff.mp (walk_len [] b)]
    simp
  | cons v ps =>
    let p : List α := v::ps
    let f := fun k : Nat => p[k]?.getD v
    have he : (List.range n).map f=p := by
      apply List.ext_getElem
      · simp [p,hp]
      · intro k h1 h2
        simp [f,p,List.getElem?_eq_getElem h2]
    change (walk p a).rotate i = (walk p b).rotate j
    rw [←he,walk_map,walk_map,←List.map_rotate,←List.map_rotate,h]

theorem no_pure {α : Type} {p : List α} {ds : List Nat}
    (g r : ℕ) (hg : 4≤g) (hp : p.length=3*g+1) (hn : NoRepeat p ds)
    (h : Hit g r) :
    ¬ (repeated (gapWord g r (X g)) (g+1) ++ [0]) <:+: ds := by
  intro hf
  obtain ⟨a,c,hac⟩ := hf
  have hP : g≤g*(2*g+1) := Nat.le_mul_of_pos_right _ (by omega)
  have hP' : 4≤g*(2*g+1) := by
    have h2 := Nat.mul_le_mul_left g (show 2≤2*g+1 by omega)
    omega
  have he := split_x g (g/2-2) (3*g/2-1) (by omega) (by omega)
  have hl := split_x g (g*(2*g+1)/2-2) (3*g/2-3) (by omega) (by omega)
  change raw (early g) ++ raw (tailEarly g) = X g at he
  change _ ++ raw (tailLate g) = X g at hl
  let jj := raw (j g r)
  have hbefore : raw (late g r) = raw (early g) ++ raw (Between g r) := by
    unfold late Between
    simp only [raw,raw_x]
    have hr := repeated_succ (X g ++ raw (j g r)) (g-1)
    rw [Nat.sub_add_cancel (by omega : 1≤g)] at hr
    rw [hr,←he]
    simp only [List.append_assoc]
  have hfull : repeated (gapWord g r (X g)) (g+1) =
      jj ++ (raw (late g r) ++ raw (tailLate g)) := by
    simp only [gapWord,←raw_j g r]
    change repeated (jj++X g) (g+1) = _
    rw [move_head]
    simp only [late,raw,raw_x,jj,List.append_assoc]
    rw [←List.append_assoc,hl]
    simp only [List.append_assoc]
  have hEhead : (raw (Between g r)).head? = some 0 := by
    let k := 3*g-2-(3*g/2-1)
    have hk : 0<k := by dsimp [k]; omega
    simp only [Between,tailEarly,rest,raw,List.append_assoc]
    obtain ⟨l,hl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    change (List.replicate k 0 ++ _).head? = some 0
    rw [hl,List.replicate_succ]
    rfl
  have hLhead : ∃ c', raw (tailLate g)=0::c' := by
    let j := 3*g-2-(3*g/2-3)
    have hj : 0<j := by dsimp [j]; omega
    refine ⟨List.replicate (j-1) 0 ++ [2] ++
      repeated (longWord (3*g)) (g*(2*g+1)-3-(g*(2*g+1)/2-2)-1) ++
      shortWord (3*g) ++ B g, ?_⟩
    simp only [tailLate,rest,raw,long,short]
    change List.replicate j 0 ++ _ = _
    rw [show j=j-1+1 by omega,List.replicate_succ]
    simp only [List.cons_append,List.append_assoc,Nat.add_sub_cancel]
  obtain ⟨c',hc'⟩ := hLhead
  have heq : ds=(a++jj++raw (early g))++raw (Between g r)++0::(c'++[0]++c) := by
    rw [←hac,hfull,hbefore,hc']
    simp only [List.append_assoc,List.cons_append,List.singleton_append]
  apply hn _ _ 0 0 _ 0 2 hEhead heq (by omega) (by omega)
  unfold Hit at h
  rw [correct,correct] at h
  have hf := rotation_lift (walk p (a++jj)) (3*g+1) ((walk_len p _).trans hp)
    (raw (early g)) (raw (late g r)) 0 2 (by simpa only [List.rotate_zero] using h)
  simpa only [hbefore,walk_app] using hf

#print axioms no_pure
end Fast535
