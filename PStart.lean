import PSound

/-! All starts of the good part are listed, or die out. -/
namespace Priced
open CoverToChains CoverToChains.Concrete CoverToChains.Concrete.Replay
open Replay8 S8Blue.Words SuperpermLowerBounds Hunter PreimageChain IntervalBound PricedBridge
open W (vertexCode)

def dead (A B S : Int) (fuel : Nat) (p : Trail) (z : Int) : Bool := deadN netF A B S fuel p z
abbrev startD (A B S : Int) (D D₂ ahead : Nat) (known : Trail → Bool) : Int → Trail → Verdict := startDN netF A B S D D₂ ahead known
def y₀ : Nat := index bk 2271560481
def complete (A B S : Int) (D D₂ ahead fuel : Nat) (known : Trail → Bool) : Bool := completeN netF y₀ A B S D D₂ ahead fuel known

theorem memA {α : Type} {M t : List α} {x y w : α} (h : w ∈ (M ++ [x]) ++ [y]) : w ∈ M ++ (x :: y :: t) := by
  simp at h ⊢; tauto

theorem y₀_eq : idx (idVtx 8) = y₀ := by
  unfold idx y₀
  congr 1

theorem open_size : openBoard.size = 5040 := by
  show (Array.replicate 5040 (1:UInt8)).size = 5040
  exact Array.size_replicate

theorem open_look {i : Nat} (h : i < 5040) : look openBoard i = 1 := by
  unfold look
  rw [dif_pos (by rw [open_size]; exact h)]
  exact Array.getElem_replicate _

section
variable (ok : numbersOK = true)
include ok

theorem open_score (A B : Int) (x : R) : score (B-4) (A-7*B) openBoard x = plain A B x := by
  have w : ∀ v, worthOf (B-4) openBoard v = B := by
    intro v
    unfold worthOf
    rw [open_look (cls_lt ok v), if_neg (by decide)]
    unfold gain
    have : ((1:UInt8).toNat : Int) = 1 := by decide
    rw [this]; ring
  unfold score plain
  rw [show (worthOf (B-4) openBoard) = fun _ => B from funext w]
  simp only [NRow.entries, List.map_map, Function.comp_def, List.map_const', List.sum_replicate,
    List.length_range, nsmul_eq_mul]
  ring

theorem loose_open {L : List R} {O : Vtx 8 → Prop} (lens : ∀ x ∈ L, 1 ≤ x.len ∧ x.len ≤ 7)
    (away : ∀ x ∈ L, ∀ a ∈ x.entries, ∀ o, O o → apart o a) (pw : (rowsEntries L).Pairwise apart) :
    Loose openBoard O L :=
  ⟨lens, fun x _ a _ => by rw [open_look (cls_lt ok a)]; decide, away, pw⟩

theorem dead_walk {A B S : Int} (L : List R) {n : Nat} {x : R} {z : Int} {s : ByteArray} {O : Vtx 8 → Prop}
    (lx : 1 ≤ x.len)
    (go : bad (run netF (B-4) (A-7*B) (fun _ _ _ => ()) (deadD S) n (idx x.lastEntry) z () s) = false)
    (rep : Rep openBoard s (fun o => o ∈ x.entries ∨ O o)) (h : Loose openBoard (fun o => o ∈ x.entries ∨ O o) L)
    (fo : Follows fwd x L) (pos : ∀ a b, L = a ++ b → a ≠ [] → 0 < z + total' (plain A B) a)
    (hz : z < S) (big : S ≤ z + total' (plain A B) L) : False := by
  induction L generalizing n x z s O with
  | nil => simp [total'] at big; omega
  | cons y t ih =>
    cases n with
    | zero => simp [run, bad] at go
    | succ n =>
      obtain ⟨j,hj,e⟩ := fwd.suc_ok x y fo.1 (next_apart lx h)
      obtain ⟨s',a,r,l⟩ := row_step (d := fwd) (base := B-4) (off := A-7*B) (z := z) open_size rep h
      rw [open_score ok] at a
      have sz := h.lens y (by simp)
      have st := (run_returns go).2 n rfl j hj (y.len-1) (by omega) _ s' (by
        rw [show at' netF.suc (5*idx x.lastEntry+j) = _ from e]; exact a)
      have p1 := pos [y] t rfl (by simp)
      simp only [total', List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Int.add_zero] at p1
      rw [show at' netF.suc (5*idx x.lastEntry+j) = _ from e, show at' netF.lst _ = _ from l] at st
      unfold deadD at st
      rw [if_neg (by omega)] at st
      by_cases b : S ≤ z + plain A B y
      · rw [if_pos b] at st; exact st.elim
      · rw [if_neg b] at st
        refine ih (O := fun o => o ∈ x.entries ∨ O o) sz.1 st r h.tail fo.2 ?_ (by omega) ?_
        · intro a b hab ne
          have := pos (y::a) b (by rw [hab]; rfl) (by simp)
          simpa [total', Int.add_assoc] using this
        · simpa [total', Int.add_assoc] using big

theorem start_walk {A B S : Int} {D D₂ ahead : Nat} {known : Trail → Bool} (L : List R) {n : Nat} {M : List R} {x : R}
    {z : Int} {s : ByteArray}
    (go : bad (run netF (B-4) (A-7*B) (fun p y k => (y/7,7-k)::p) (startD A B S D D₂ ahead known) n (idx x.lastEntry) z
      (enc (M ++ [x])).reverse s) = false)
    (lens : ∀ y ∈ M ++ (x :: L), 1 ≤ y.len ∧ y.len ≤ 7) (pw : (rowsEntries (M ++ (x :: L))).Pairwise apart)
    (rep : Rep openBoard s (fun o => o ∈ x.entries ∨ o ∈ rowsEntries M))
    (fo : Follows fwd x L) (pos : ∀ a b, L = a ++ b → a ≠ [] → 0 < z + total' (plain A B) a)
    (hz : z < S) (big : S ≤ z + total' (plain A B) L) :
    ∃ a b, L = a ++ b ∧ known (enc (M ++ (x :: a))) = true := by
  induction L generalizing n M x z s with
  | nil => simp [total'] at big; omega
  | cons y t ih =>
    cases n with
    | zero => simp [run, bad] at go
    | succ n =>
      have h : Loose openBoard (fun o => o ∈ x.entries ∨ o ∈ rowsEntries M) (y::t) := by
        have e : rowsEntries (M ++ (x :: y :: t)) = rowsEntries M ++ (x.entries ++ rowsEntries (y::t)) := by
          rw [entries_cat]; simp [rowsEntries]
        rw [e, List.pairwise_append, List.pairwise_append] at pw
        refine loose_open ok (fun w hw => lens w (by simp at hw ⊢; tauto)) ?_ pw.2.1.2.1
        rintro w hw a ha o (ho|ho)
        · exact pw.2.1.2.2 o ho a (List.mem_flatMap.mpr ⟨w,hw,ha⟩)
        · exact pw.2.2 o ho a (List.mem_append_right _ (List.mem_flatMap.mpr ⟨w,hw,ha⟩))
      have lx := (lens x (by simp)).1
      obtain ⟨j,hj,e⟩ := fwd.suc_ok x y fo.1 (next_apart lx h)
      obtain ⟨s',a,r,l⟩ := row_step (d := fwd) (base := B-4) (off := A-7*B) (z := z) open_size rep h
      rw [open_score ok] at a
      have sz := h.lens y (by simp)
      have st := (run_returns go).2 n rfl j hj (y.len-1) (by omega) _ s' (by
        rw [show at' netF.suc (5*idx x.lastEntry+j) = _ from e]; exact a)
      have p1 := pos [y] t rfl (by simp)
      simp only [total', List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Int.add_zero] at p1
      rw [show at' netF.suc (5*idx x.lastEntry+j) = _ from e, show at' netF.lst _ = _ from l] at st
      have trail : ((7 * idx y.entry / 7, 7 - (6 - (y.len-1))) :: (enc (M ++ [x])).reverse) =
          (enc ((M ++ [x]) ++ [y])).reverse := by
        have e1 : 7 * idx y.entry / 7 = idx y.entry := by omega
        have e2 : 7 - (6 - (y.len-1)) = y.len := by omega
        rw [e1, e2]
        simp [enc]
      rw [show fwd.first y = y.entry from rfl, trail] at st
      unfold startD startDN at st
      rw [if_neg (by omega), List.reverse_reverse] at st
      have found : known (enc ((M ++ [x]) ++ [y])) = true →
          ∃ a b, y :: t = a ++ b ∧ known (enc (M ++ (x :: a))) = true := by
        intro k
        exact ⟨[y],t,rfl,by simpa using k⟩
      by_cases b : S ≤ z + plain A B y
      · rw [if_pos b] at st
        by_cases k : known (enc ((M ++ [x]) ++ [y])) = true
        · exact found k
        · rw [if_neg k] at st; exact st.elim
      · rw [if_neg b] at st
        have pos' : ∀ a b, t = a ++ b → a ≠ [] → 0 < z + plain A B y + total' (plain A B) a := by
          intro a b hab ne
          have := pos (y::a) b (by rw [hab]; rfl) (by simp)
          simpa [total', Int.add_assoc] using this
        have big' : S ≤ z + plain A B y + total' (plain A B) t := by
          simpa [total', Int.add_assoc] using big
        have further : bad (run netF (B-4) (A-7*B) (fun p y k => (y/7,7-k)::p) (startD A B S D D₂ ahead known) n (idx y.lastEntry)
            (z + plain A B y) (enc ((M ++ [x]) ++ [y])).reverse s') = false →
            ∃ a b, y :: t = a ++ b ∧ known (enc (M ++ (x :: a))) = true := by
          intro st'
          obtain ⟨a,b,hab,k⟩ := ih (M := M ++ [x]) (x := y) st'
            (fun w hw => lens w (by simp at hw ⊢; tauto))
            (by rw [List.append_assoc, List.singleton_append]; exact pw)
            (by
              intro v hv hO
              apply r v hv
              rintro o (ho|ho|ho)
              · exact hO o (Or.inl ho)
              · exact hO o (Or.inr (by rw [entries_cat]; simp [rowsEntries, ho]))
              · exact hO o (Or.inr (by rw [entries_cat]; exact List.mem_append_left _ ho)))
            fo.2 pos' (by omega) big'
          exact ⟨y::a,b,by rw [hab]; rfl,by rw [List.append_assoc, List.singleton_append] at k; exact k⟩
        by_cases deep : D ≤ (enc ((M ++ [x]) ++ [y])).reverse.length
        · rw [if_pos deep] at st
          by_cases k : known (enc ((M ++ [x]) ++ [y])) = true
          · exact found k
          · simp only [k, Bool.false_or] at st
            by_cases dd : deadN netF A B S ahead (enc ((M ++ [x]) ++ [y])) (z + plain A B y) = true
            · exfalso
              unfold deadN at dd
              have la : (enc ((M ++ [x]) ++ [y])).getLast? = some (idx y.entry, y.len) := by simp [enc]
              rw [la] at dd
              simp only [Bool.not_eq_true'] at dd
              rw [show at' netF.lst (7*idx y.entry+(y.len-1)) = idx y.lastEntry from l] at dd
              refine dead_walk ok t (O := fun o => o ∈ x.entries ∨ o ∈ rowsEntries M) sz.1 dd ?_ h.tail fo.2 pos' (by omega) big'
              intro v hv hO
              apply drop_free ok
              · intro w hw
                exact (lens w (memA hw)).2
              · intro o ho
                rw [entries_cat, entries_cat] at ho
                simp only [List.mem_append] at ho
                apply hO
                have one : ∀ w : R, rowsEntries [w] = w.entries := by intro w; simp [rowsEntries]
                rw [one, one] at ho
                rcases ho with (ho|ho)|ho
                · exact Or.inr (Or.inr ho)
                · exact Or.inr (Or.inl ho)
                · exact Or.inl ho
            · rw [if_neg dd] at st
              by_cases room : (enc ((M ++ [x]) ++ [y])).reverse.length < D₂
              · rw [if_pos room] at st; exact further st
              · rw [if_neg room] at st; exact st.elim
        · rw [if_neg deep] at st
          exact further st

theorem covered {A B S : Int} {D D₂ ahead fuel : Nat} {known : Trail → Bool}
    (yes : complete A B S D D₂ ahead fuel known = true)
    {K : List (List R)} (h : Counter K reps) {T : Int} {pre P : List R} (st : Start K A B T pre P)
    (big : S ≤ total' (plain A B) P) : ∃ a b, P = a ++ b ∧ known (enc a) = true := by
  obtain ⟨t,rfl⟩ := st.head
  obtain ⟨X,Y,hK⟩ := st.mem
  unfold complete completeN at yes
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at yes
  obtain ⟨lt,go⟩ := yes
  let o : R := ⟨idVtx 8,7⟩
  have mem : pre ++ (o::t) ∈ K := by rw [hK]; simp [o]
  have sub : (o::t).Sublist K.flatten :=
    (List.sublist_append_right pre _).trans (List.sublist_flatten_of_mem mem)
  have lens : ∀ y ∈ o::t, 1 ≤ y.len ∧ y.len ≤ 7 := fun y hy => h.lens y (sub.subset hy)
  have pw : (rowsEntries (o::t)).Pairwise apart := h.distinct.sublist (entries_sub sub)
  have one : plain A B o = A := by simp [plain, o]
  have eo : enc [o] = [(y₀,7)] := by simp [enc, o, y₀_eq]
  have lst : at' netF.lst (7*y₀+6) = idx o.lastEntry := by
    have := fwd.lst_ok o (by simp [o]) (by simp [o])
    rw [← y₀_eq]
    exact this
  rw [lst] at go
  have ch := (chain_of_seams (h.links _ mem).2).right_of_append
  obtain ⟨a,b,hab,k⟩ := start_walk ok t (M := []) (x := o) (by rw [List.nil_append, eo]; exact go) lens pw
    (by
      intro v hv hO
      rw [← eo]
      apply drop_free ok (by intro w hw; exact (lens w (by simp at hw; simp [hw])).2)
      intro w hw
      exact hO w (Or.inl (by simpa [rowsEntries] using hw)))
    (follows_of_chain ch)
    (by
      intro a b hab ne
      have := st.up (o::a) b (by rw [hab]; rfl) (by simp)
      simp only [total', List.map_cons, List.sum_cons, one] at this ⊢
      exact this)
    lt
    (by
      have : total' (plain A B) (o::t) = A + total' (plain A B) t := by
        simp only [total', List.map_cons, List.sum_cons, one]
      rw [← this]; exact big)
  exact ⟨o::a,b,by rw [hab]; rfl,by simpa using k⟩

/-- All starts for `q` chains (or at least `q`) are closed: no counter-example with that many chains. -/
theorem no_family {A B S : Int} {D D₂ ahead fuel : Nat} {known : Trail → Bool} {q : Nat} {more : Bool}
    (yes : complete A B S D D₂ ahead fuel known = true)
    (cert : ∀ p, known p = true → ∃ c : Cert, c.path = p ∧ closed q more A B c = true)
    (ha : 0 < A) (hab : A < B) (hq : 1 ≤ q) (pos : 0 < 5040 * B + (7*B-A) * (q - 772))
    (top : (S-1) * q < 5040 * B + (7*B-A) * (q - 772)) (slope : more = true → S - 1 ≤ 7*B-A)
    {F : List (List R)} (h : Counter F reps) (len : if more then q ≤ F.length else F.length = q) : False := by
  have d : (0:Int) ≤ (F.length:Int) - q := by cases more <;> simp at len <;> omega
  have pos' : 0 < 5040 * B + (7*B-A) * (F.length - 772) := by nlinarith
  obtain ⟨K,pre,P,hK,lK,st⟩ := start_exists (reps_apart ok) (reps_cover ok) (reps_len ok) h ha hab pos'
  have big : S ≤ total' (plain A B) P := by
    by_contra! small
    have b := st.big
    rw [lK] at b
    have : total' (plain A B) P ≤ S - 1 := by omega
    have l0 : (0:Int) ≤ F.length := Int.natCast_nonneg _
    have b1 : (F.length:Int) * total' (plain A B) P ≤ F.length * (S-1) := mul_le_mul_of_nonneg_left this l0
    cases more with
    | false =>
      have : F.length = q := by simpa using len
      rw [this] at b b1
      nlinarith
    | true =>
      have := slope rfl
      nlinarith [mul_nonneg d (sub_nonneg.mpr this)]
  obtain ⟨a,b,hP,k⟩ := covered ok yes hK st big
  obtain ⟨c,hc,cl⟩ := cert _ k
  rw [hP] at st
  exact closed_sound ok hK (by rw [lK]; exact len) st hc cl

/-- The bound, from the computed cases: 1 to 7 chains, and 8 or more. -/
theorem lower_of_cases
    (few : ∀ q, 1 ≤ q → q ≤ 7 → ∀ F, Counter F reps → F.length = q → False)
    (many : ∀ F, Counter F reps → 8 ≤ F.length → False)
    (word : List (Fin 8)) (covers : SuperpermutationBounds.Covers word) : 46137 ≤ word.length := by
  apply lower_conditional reps (reps_apart ok) (reps_len ok) (reps_cover ok) _ word covers
  intro F h
  by_cases big : 8 ≤ F.length
  · exact many F h big
  by_cases one : 1 ≤ F.length
  · exact few F.length one (by omega) F h rfl
  have z : F = [] := by cases F with
    | nil => rfl
    | cons a t => simp at one
  subst z
  have s := counter_score h (fun _ => 2) (fun _ _ _ => rfl) 13 (by
    have e : ∀ x : R, (x.entries.map (fun _ => (2:Int))).sum = x.len * 2 := by
      intro x; simp [NRow.entries]
    refine ⟨by omega,?_,?_⟩
    · intro x hx
      dsimp only
      rw [e]
      have : x.len ≤ 6 := hx
      omega
    · intro x y hx
      dsimp only
      rw [e, e]
      have := hx.1
      omega)
  rw [List.map_const', List.sum_replicate, reps_len ok] at s
  norm_num at s

end
end Priced
