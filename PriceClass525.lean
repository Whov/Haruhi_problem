import Mathlib.Tactic
namespace PriceClass525
inductive Tile where
  | single (x : ℕ)
  | pair (x y : ℕ)
  deriving DecidableEq
def Q (m : ℕ) := 2*m*(m+1)
def M (m : ℕ) := Q m+m
def endChain : Tile→ℕ
  | .single x=>x
  | .pair _ y=>y
def interior (m : ℕ) : Tile→Prop
  | .single x => x≤Q m
  | .pair x y => x≤M m ∧ Q m<x ∧ y≤Q m-1 ∧ (Q m+2≤x → y≤Q m-2)
def Z (m : ℕ) := Tile.pair (M m) (Q m-2)
def A (m : ℕ) := Tile.pair (M m-1) (Q m-2)
def B (m : ℕ) := Tile.pair (M m) (Q m-3)
def S (m : ℕ) := Tile.single (Q m)
def score (m : ℕ) : Tile→ℤ
  | .single x => (M m:ℤ) + Q m - 3 - 2*x
  | .pair x y => 2*((M m:ℤ) + Q m - 3 - x-y)
theorem qlarge {m : ℕ} (hm : 4≤m) : m+6≤Q m := by
  unfold Q
  have h : 0≤(m:ℤ)-4 := by omega
  have hh := mul_nonneg h (show 0≤(m:ℤ) by positivity)
  exact_mod_cast (show (m:ℤ)+6≤2*(m:ℤ)*((m:ℤ)+1) by nlinarith)
theorem maximal_right_has_long_tail {m : ℕ} {t : Tile} (hm : 4≤m)
    (hi : interior m t) (hs : score m t≤2) : m+2≤endChain t := by
  have hQ := qlarge hm
  cases t with
  | single x =>
    have he : (M m : ℤ) = (Q m:ℤ)+m := by simp [M]
    simp only [score,endChain] at *
    omega
  | pair x y =>
    simp only [interior,score,endChain] at *
    omega

theorem zero_price {m : ℕ} {t : Tile} (hm : 4≤m) (hi : interior m t) :
    (score m t = -2 ↔ t=Z m) ∧
    (score m t = 0 ↔ t=A m ∨ t=B m) ∧
    (score m t = 1 ↔ t=S m ∧ m=4) := by
  have hQ := qlarge hm
  have hM : M m=Q m+m := rfl
  cases t with
  | single x =>
    simp only [interior,score,Z,A,B,S,Tile.single.injEq,reduceCtorEq,false_or] at *
    refine ⟨?_, ?_, ?_⟩ <;> constructor <;> intro hh <;> (first | contradiction | omega)
  | pair x y =>
    simp only [interior,score,Z,A,B,S,Tile.pair.injEq,reduceCtorEq,false_and] at *
    by_cases hx : Q m+2≤x
    · have hy := hi.2.2.2 hx
      refine ⟨?_, ?_, ?_⟩ <;> constructor <;> intro hh <;> (first | contradiction | omega)
    · refine ⟨?_, ?_, ?_⟩ <;> constructor <;> intro hh <;> (first | contradiction | omega)

theorem score_floor {m : ℕ} {t : Tile} (hm : 4≤m) (hi : interior m t) :
    -2 ≤ score m t ∧ score m t ≠ -1 := by
  have hQ := qlarge hm
  have hM : M m=Q m+m := rfl
  cases t with
  | single x => simp only [interior,score] at *; omega
  | pair x y =>
    simp only [interior,score] at *
    by_cases hx : Q m+2≤x
    · have hy := hi.2.2.2 hx
      omega
    · omega

inductive Tag where
  | H | Z | A | S | C | B
  deriving DecidableEq

def classify (m : ℕ) (t : Tile) : Tag :=
  if t=Z m then .Z else if t=A m then .A else if t=S m then .S else if t=B m then .B
  else if score m t=2 then .C else .H

def potential (t : Tag) : ℤ :=
  match t with
  | .Z | .A | .S => 2
  | _ => 0

def allowed : Tag→Tag→Prop
  | .H, .Z | .H, .B | .Z, .A | .Z, .C | .A, .A | .A, .C | .S, .A | .S, .C => True
  | _,_ => False

def scoreFits (t : Tag) (s : ℤ) : Prop :=
  match t with
  | .Z => s = -2
  | .A | .B => s = 0
  | .S => 1≤s
  | .C => s=2
  | .H => 3≤s

theorem tag_score {m : ℕ} {t : Tile} (hm : 4≤m) (hi : interior m t) :
    scoreFits (classify m t) (score m t) := by
  obtain ⟨z,a,o⟩ := zero_price hm hi
  obtain ⟨mn,negone⟩ := score_floor hm hi
  unfold classify
  split_ifs with hz ha hs hb hC
  · exact z.mpr hz
  · exact a.mpr (Or.inl ha)
  · change 1≤score m t
    subst t
    simp only [score,S]
    have hM : M m=Q m+m := rfl
    omega
  · exact a.mpr (Or.inr hb)
  · exact hC
  · change 3≤score m t
    have h1 : score m t ≠ -2 := fun e => hz (z.mp e)
    have h2 : score m t ≠ 0 := fun e => (a.mp e).elim ha hb
    have h3 : score m t ≠ 1 := fun e => hs (o.mp e).1
    omega

/-- The geometry supplies forbidden incoming edges to Z/B from low-score
sources. No exclusion with a nearly maximal middle chain is needed. -/
theorem zero_graph {x y : Tag} {sx sy : ℤ}
    (hx : scoreFits x sx) (hy : scoreFits y sy)
    (forbid : (y=.Z ∨ y=.B) → 2 < sx ∧ potential x=0) :
    0≤sy+potential y-potential x ∧
      (sy+potential y-potential x=0 → allowed x y) := by
  cases x <;> cases y <;> simp [scoreFits,potential,allowed] at * <;> omega

#print axioms zero_graph
#print axioms tag_score
#print axioms maximal_right_has_long_tail
#print axioms zero_price
end PriceClass525
