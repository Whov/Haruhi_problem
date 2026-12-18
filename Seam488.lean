import Flatten487
import LowerBounds.SSound

namespace Seam488
open Escape460 Literal485
open SuperpermLowerBounds

theorem seam_literal {k : ℕ} (hk : 3 ≤ k) {u v : List ℕ}
    (hu : S.PermW k u) (hv : S.PermW k v) (hlink : S.WLink k 3 u v)
    (hne : ∀ r, u.rotate r ≠ v) :
    ∃ t < 5, v = seam t (u.rotate (k-1)) := by
  obtain ⟨a,b,c,Y,t0,t1,t2,hxe,_,hv2,ht0,ht1,ht2,h01,h02,h12⟩ :=
    S.seam_cases hk (hu.rotate (k-1)) hv hlink
  have hid : ¬ (t0 = a ∧ t1 = b ∧ t2 = c) := by
    rintro ⟨rfl,rfl,rfl⟩
    apply hne (k-1+3)
    rw [← List.rotate_rotate,hxe,hv2]
    simp [List.rotate_cons_succ]
  rw [hxe,hv2]
  rcases ht0 with rfl | rfl | rfl <;>
  rcases ht1 with rfl | rfl | rfl <;>
  rcases ht2 with rfl | rfl | rfl
  all_goals first
    | exact absurd rfl h01
    | exact absurd rfl h02
    | exact absurd rfl h12
    | exact absurd ⟨rfl,rfl,rfl⟩ hid
    | exact ⟨0,by omega,rfl⟩
    | exact ⟨1,by omega,rfl⟩
    | exact ⟨2,by omega,rfl⟩
    | exact ⟨3,by omega,rfl⟩
    | exact ⟨4,by omega,rfl⟩

theorem exit_last {k : ℕ} (_hk : 2 ≤ k) (p : List α) (a : α)
    (hp : p.length = k-1) (s : Nat) (hs : 0 < s) (hmax : s ≤ k-1) :
    (atOffset p a (s-1)).rotate (k-1) =
      a :: p.rotate (p.length-1-(k-1-s)) := by
  unfold atOffset
  have hr : (p.rotate (s-1)).length = k-1 := by simp [hp]
  rw [← hr,List.rotate_append_length_eq,List.singleton_append]
  congr 2
  omega

theorem seam_from_first {k : ℕ} (hk : 3 ≤ k) (p : List ℕ) (a : ℕ)
    (hp : p.length = k-1) (s : Nat) (hs : 0 < s) (hmax : s ≤ k-1)
    {u v : List ℕ} (hu : S.PermW k u) (hv : S.PermW k v) (hlink : S.WLink k 3 u v)
    (hne : ∀ r, u.rotate r ≠ v) (he : u = atOffset p a (s-1)) :
    ∃ t < 5, v = step (k-1-s) t (p++[a]) := by
  obtain ⟨t,ht,hv'⟩ := seam_literal hk hu hv hlink hne
  exact ⟨t,ht,by rw [hv',he,exit_last (by omega) p a hp s hs hmax,step_split,move]⟩


def MatchesLiteral (k : Nat) : List (Nat × Nat) → List (List (List Nat)) → Prop
  | [], Q :: _ => Q ≠ []
  | [], [] => False
  | (d,t) :: rest, P :: Q :: tail =>
    ∃ (hP : P ≠ []) (hQ : Q ≠ []),
      k-1-P.length = d ∧
      Q.head hQ = seam t ((P.getLast hP).rotate (k-1)) ∧
      MatchesLiteral k rest (Q :: tail)
  | _ :: _, _ => False

theorem extract_literal {k : Nat} (hk : 3 ≤ k) :
    ∀ (L : List (List (List Nat))), L ≠ [] → S.IsWChain k L →
      ∃ (ts : List (Nat × Nat)) (d_last : Nat),
        S.wdef k L = ts.map Prod.fst ++ [d_last] ∧
        (∀ dt ∈ ts, dt.2 < 5) ∧
        MatchesLiteral k ts L
  | [], hne, _ => absurd rfl hne
  | [P], _, hchain =>
    ⟨[], k - 1 - P.length, by simp [S.wdef], by simp, hchain.pieces_ne P List.mem_cons_self⟩
  | P :: Q :: tail, _, hchain => by
    have hP : P ≠ [] := hchain.pieces_ne P List.mem_cons_self
    have hQ : Q ≠ [] := hchain.pieces_ne Q (by simp)
    have hchain' : S.IsWChain k (Q :: tail) := hchain.infix ⟨[P], [], by simp⟩
    obtain ⟨ts', d_last, hwdef', ht5', hmatch'⟩ :=
      extract_literal hk (Q :: tail) (List.cons_ne_nil _ _) hchain'
    have hu : S.PermW k (P.getLast hP) := hchain.words P List.mem_cons_self _ (List.getLast_mem hP)
    have hv : S.PermW k (Q.head hQ) := hchain.words Q (by simp) _ (List.head_mem hQ)
    have hlink : S.WLink k 3 (P.getLast hP) (Q.head hQ) :=
      (List.isChain_cons_cons.mp hchain.seams).1 hP hQ
    have hne_uv : ¬ P.getLast hP ~r Q.head hQ := by
      have hp := hchain.classes
      rw [List.flatten_cons, List.pairwise_append] at hp
      exact hp.2.2 _ (List.getLast_mem hP) _
        (List.mem_flatten.mpr ⟨Q, List.mem_cons_self, List.head_mem hQ⟩)
    obtain ⟨t, ht5, hcodeQ⟩ := seam_literal hk hu hv hlink (fun r hr => hne_uv ⟨r, hr⟩)
    refine ⟨(k - 1 - P.length, t) :: ts', d_last, ?_, ?_, ⟨hP, hQ, rfl, hcodeQ, hmatch'⟩⟩
    · simp only [S.wdef, List.map_cons, List.cons_append] at hwdef' ⊢
      exact congrArg (List.cons (k - 1 - P.length)) hwdef'
    · intro dt hdt
      rcases List.mem_cons.mp hdt with rfl | hdt'
      · exact ht5
      · exact ht5' dt hdt'

theorem doorW_rot_last {k : Nat} (hk : 2 ≤ k) {pre : List Nat} {last : Nat}
    (hpre : pre.length = k - 1) :
    S.doorW ((pre ++ [last]).rotate (k - 1)) = pre.rotate 1 ++ [last] := by
  have hrot : (pre ++ [last]).rotate (k - 1) = last :: pre := by
    rw [← hpre, List.rotate_append_length_eq]; rfl
  rw [hrot]
  cases pre with
  | nil => simp at hpre; omega
  | cons a rest =>
    rw [S.doorW_cons]
    simp [List.rotate_cons_succ, List.append_assoc]

theorem piece_getElem_rot {k : Nat} (hk : 2 ≤ k) :
    ∀ (P : List (List Nat)) (pre : List Nat) (last : Nat),
      pre.length = k - 1 →
      List.IsChain (S.DoorEq k) P →
      (h0 : 0 < P.length) →
      P[0] = pre ++ [last] →
      ∀ (j : Nat) (hj : j < P.length), P[j] = pre.rotate j ++ [last] := by
  intro P pre last hpre hdoor h0 hp0 j
  induction j with
  | zero => intro _; simpa using hp0
  | succ j ih =>
    intro hj
    have hj' : j < P.length := by omega
    have hstep : S.DoorEq k P[j] P[j + 1] := (List.isChain_iff_getElem.mp hdoor) j hj
    unfold S.DoorEq at hstep
    rw [hstep, ih hj']
    have hrotlen : (pre.rotate j).length = k - 1 := by rw [List.length_rotate, hpre]
    rw [doorW_rot_last hk hrotlen, List.rotate_rotate]

theorem match_first_step {k d t : Nat} (hk : 3 ≤ k)
    {P Q : List (List Nat)} {rest : List (Nat × Nat)} {tail : List (List (List Nat))}
    (h : MatchesLiteral k ((d,t)::rest) (P::Q::tail))
    (hdoor : List.IsChain (S.DoorEq k) P) (hmax : P.length ≤ k-1)
    (p : List Nat) (a : Nat) (hp : p.length = k-1)
    (hP : P ≠ []) (hQ : Q ≠ []) (first : P.head hP = p++[a]) :
    Q.head hQ = step d t (P.head hP) := by
  obtain ⟨_,_,hd,hseam,_⟩ := h
  have hpos : 0 < P.length := List.length_pos_of_ne_nil hP
  have h0 : P[0] = p++[a] := by rwa [← List.head_eq_getElem_zero hP]
  have he := piece_getElem_rot (by omega : 2 ≤ k) P p a hp hdoor hpos h0
    (P.length-1) (by omega)
  rw [← List.getLast_eq_getElem hP] at he
  change P.getLast hP = atOffset p a (P.length-1) at he
  rw [hseam,he,exit_last (by omega) p a hp P.length hpos hmax,first,← hd,step_split,move]

#print axioms match_first_step
#print axioms extract_literal
#print axioms seam_literal
#print axioms seam_from_first
end Seam488
