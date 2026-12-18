import Fast535
namespace Mixed535
open Fast535
open Defect464 FixedHeld447 PeriodTable464 Literal470 CropTable465
set_option maxRecDepth 12000
set_option maxHeartbeats 1500000

def y (g : ℕ) : Prog := .seq (aa g) (.seq (.rep (long g) (g-3)) (short g))
def ep (g : ℕ) : Prog := lead g (g*(2*g+1)-g-5) (3*g-2)
def es (g : ℕ) : Prog := .seq (.lit [2]) (.seq (.rep (long g) (g+2)) (.seq (short g)
    (.seq (.rep (long g) (g-3)) (short g))))
def jp (g r : ℕ) : Prog :=
  .seq (.rep (ee g) (r-3)) (.seq (aa g) (lead g (g-3) (3*g-2)))
def lp (g r : ℕ) : Prog :=
  .seq (y g) (.seq (.rep (.seq (Fast535.j g r) (x g)) (2*g-3)) (jp g r))
def mid (g r : ℕ) : Prog :=
  .seq (es g) (.seq (.rep (.seq (Fast535.j g r) (x g)) (2*g-3)) (jp g r))

theorem split_y (g : ℕ) (hg : 4≤g) : raw (ep g) ++ raw (es g) = raw (y g) := by
  have hP : g+5≤g*(2*g+1) := by
    have h := Nat.mul_le_mul_left g (show 3≤2*g+1 by omega)
    omega
  simp only [ep,es,y,lead,raw,long,short,aa,List.append_assoc]
  rw [←List.append_assoc (List.replicate (3*g-2) 0) [2]]
  change repeated (longWord (3*g)) (g*(2*g+1)-g-5) ++
    (longWord (3*g) ++ (repeated (longWord (3*g)) (g+2) ++ _)) =
    repeated (longWord (3*g)) (g*(2*g+1)-2) ++ _
  rw [←List.append_assoc (longWord (3*g)) (repeated (longWord (3*g)) (g+2)),
    ←repeated_succ (longWord (3*g)),←List.append_assoc,←repeat_add]
  congr 2
  omega

theorem split_j (g r : ℕ) (hg : 4≤g) (hr : 3≤r) :
    raw (jp g r) ++ 2::raw (short g) = raw (Fast535.j g r) := by
  have hb : raw (lead g (g-3) (3*g-2)) ++ 2::raw (short g) = B g := by
    simp only [lead,raw,long,short,B,List.append_assoc]
    rw [←show [2] ++ shortWord (3*g) = 2::shortWord (3*g) by rfl,
      ←List.append_assoc (List.replicate (3*g-2) 0) [2]]
    change repeated (longWord (3*g)) (g-3) ++
      (longWord (3*g) ++ shortWord (3*g)) = _
    have hj := repeat_add (longWord (3*g)) (g-3) 1
    have hone : repeated (longWord (3*g)) 1 = longWord (3*g) := by simp [repeated]
    rw [hone,show g-3+1=g-2 by omega] at hj
    rw [←List.append_assoc (repeated (longWord (3*g)) (g-3)),←hj]
  simp only [jp,raw,raw_ee,raw_j,List.append_assoc,hb]
  change repeated (E g) (r-3) ++ (A g ++ B g) = _
  change repeated (E g) (r-3) ++ E g = _
  have hj := repeat_add (E g) (r-3) 1
  have hone : repeated (E g) 1=E g := by simp [repeated]
  rw [hone,show r-3+1=r-2 by omega] at hj
  exact hj.symm

def Hit (g r : ℕ) : Prop :=
    run (ep g) (List.range (3*g+1)) = (run (lp g r) (List.range (3*g+1))).rotate 2

theorem no_mixed {α : Type} {p : List α} {ds : List Nat} (g r : ℕ)
    (hg : 4≤g) (hr : 3≤r) (hp : p.length=3*g+1)
    (hn : NoRepeat p ds) (h : Hit g r) :
    ¬ (raw (y g) ++ repeated (gapWord g r (X g)) (2*g-3) ++ raw (Fast535.j g r)) <:+: ds := by
  intro hf
  obtain ⟨a,c,hac⟩ := hf
  have hmid : raw (lp g r) = raw (ep g) ++ raw (mid g r) := by
    simp only [lp,mid,raw,←split_y g hg,List.append_assoc]
  have hx : raw (.seq (Fast535.j g r) (x g)) = gapWord g r (X g) := by
    simp only [raw,raw_x,raw_j,gapWord]
  have heq : ds=(a++raw (ep g))++raw (mid g r)++2::(raw (short g)++c) := by
    rw [←hac,←split_j g r hg hr,←split_y g hg,←hx]
    simp only [mid,raw,List.append_assoc,List.cons_append]
  apply hn _ _ 2 2 _ 0 2 (by rfl) heq (by omega) (by omega)
  unfold Hit at h
  rw [correct,correct] at h
  have hf := rotation_lift (walk p a) (3*g+1) ((walk_len p _).trans hp)
    (raw (ep g)) (raw (lp g r)) 0 2 (by simpa only [List.rotate_zero] using h)
  simpa only [hmid,walk_app] using hf

#print axioms no_mixed
end Mixed535
