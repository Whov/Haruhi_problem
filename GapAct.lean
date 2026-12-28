import LowerBounds.TropicFast

/-!
# Walking along pieces moves the letters of a word

The entry word of a later piece is a rearrangement of the entry word of the first one, and which
rearrangement it is depends only on the pieces between. So the walk along a whole gap can be done
by one table (`act`).
-/

namespace SuperpermLowerBounds.Tropic.GapA

open S

/-- `F` rearranges words of length `k`. -/
def Moves (k : Nat) (F : Nat → Nat) : Prop :=
  ∃ G : List Nat → List Nat, (∀ v, v.length = k → (G v).length = k ∧ ∀ a ∈ G v, a ∈ v) ∧
    (∀ v, v.length = k → (∀ a ∈ v, a < 16) → F (code v) = code (G v)) ∧
    ∀ (f : Nat → Nat) v, v.length = k → G (v.map f) = (G v).map f

theorem Moves.id (k : Nat) : Moves k fun c => c :=
  ⟨fun v => v, fun _ h => ⟨h, fun _ ha => ha⟩, fun _ _ _ => rfl, fun _ _ _ => rfl⟩

theorem Moves.comp {k : Nat} {F1 F2 : Nat → Nat} (h1 : Moves k F1) (h2 : Moves k F2) :
    Moves k fun c => F2 (F1 c) := by
  obtain ⟨G1, a1, b1, c1⟩ := h1
  obtain ⟨G2, a2, b2, c2⟩ := h2
  refine ⟨fun v => G2 (G1 v), fun v hv => ⟨(a2 _ (a1 v hv).1).1, fun a ha => (a1 v hv).2 _ ((a2 _ (a1 v hv).1).2 a ha)⟩,
    fun v hv hd => ?_, fun f v hv => ?_⟩
  · show F2 (F1 (code v)) = code (G2 (G1 v))
    rw [b1 v hv hd, b2 _ (a1 v hv).1 fun a ha => hd a ((a1 v hv).2 a ha)]
  · show G2 (G1 (v.map f)) = (G2 (G1 v)).map f
    rw [c1 f v hv, c2 f _ (a1 v hv).1]

/-- The seam on words. -/
def w3L (t : Nat) : List Nat → List Nat
  | a :: b :: c :: Y => Y ++ (match t with
    | 0 => [a, c, b]
    | 1 => [b, a, c]
    | 2 => [b, c, a]
    | 3 => [c, a, b]
    | _ => [c, b, a])
  | v => v

theorem moves_w3 {k : Nat} (hk : 3 ≤ k) (t : Nat) : Moves k fun c => w3Code k c t := by
  refine ⟨w3L t, fun v hv => ?_, fun v hv hd => ?_, fun f v hv => ?_⟩
  · obtain ⟨a, b, c, Y, rfl, hY⟩ : ∃ a b c Y, v = a :: b :: c :: Y ∧ Y.length = k - 3 := by
      match v, hv with
      | a :: b :: c :: Y, hv => exact ⟨a, b, c, Y, rfl, by simp at hv; omega⟩
      | [], hv => simp at hv; omega
      | [_], hv => simp at hv; omega
      | [_, _], hv => simp at hv; omega
    rcases t with _ | _ | _ | _ | t <;>
      exact ⟨by simp [w3L]; omega, fun x hx => by simp [w3L] at hx ⊢; tauto⟩
  · obtain ⟨a, b, c, Y, rfl, hY⟩ : ∃ a b c Y, v = a :: b :: c :: Y ∧ Y.length = k - 3 := by
      match v, hv with
      | a :: b :: c :: Y, hv => exact ⟨a, b, c, Y, rfl, by simp at hv; omega⟩
      | [], hv => simp at hv; omega
      | [_], hv => simp at hv; omega
      | [_, _], hv => simp at hv; omega
    obtain ⟨hpY, hpa, hpb, hpc⟩ := six_parts k a b c Y hY hd hk
    rcases t with _ | _ | _ | _ | t <;>
      (dsimp only [w3Code, w3L]; rw [hpY, hpa, hpb, hpc]; exact (code_append3 _ _ _ _).symm)
  · match v, hv with
    | a :: b :: c :: Y, hv => rcases t with _ | _ | _ | _ | t <;> simp [w3L]
    | [], hv => simp at hv; omega
    | [_], hv => simp at hv; omega
    | [_, _], hv => simp at hv; omega

theorem moves_exc {k : Nat} (hk : 1 ≤ k) : Moves k fun c => exc k c :=
  ⟨fun v => v.rotate (k - 1), fun v hv => ⟨by simp [hv], fun a ha => List.mem_rotate.mp ha⟩,
    fun v hv hd => exc_code k v hv hd hk, fun f v _ => by rw [List.map_rotate]⟩

theorem moves_advance {k r : Nat} (hk : 2 ≤ k) (hr : r ≤ k - 1) : Moves k fun c => pieceAdvance k r c := by
  have key : ∀ v : List Nat, v.length = k → ∃ pre last, v = pre ++ [last] ∧ pre.length = k - 1 := by
    intro v hv
    have hne : v ≠ [] := by intro h; subst h; simp at hv; omega
    exact ⟨v.dropLast, v.getLast hne, (List.dropLast_append_getLast hne).symm, by simp [hv]⟩
  refine ⟨fun v => v.dropLast.rotate r ++ v.drop (k - 1), fun v hv => ?_, fun v hv hd => ?_, fun f v hv => ?_⟩
  · refine ⟨by simp only [List.length_append, List.length_rotate, List.length_dropLast, List.length_drop, hv]; omega, fun a ha => ?_⟩
    rcases List.mem_append.mp ha with ha | ha
    · exact List.dropLast_subset _ (List.mem_rotate.mp ha)
    · exact List.mem_of_mem_drop ha
  · obtain ⟨pre, last, rfl, hp⟩ := key v hv
    have h1 : (pre ++ [last]).drop (k - 1) = [last] := by rw [← hp, List.drop_left]
    simp only [h1, List.dropLast_concat]
    exact pieceAdvance_code hk hp (fun a ha => hd a (by simp [ha])) (hd last (by simp)) hr
  · simp [List.map_dropLast, List.map_rotate, List.map_drop]

theorem moves_step {k d t : Nat} (hk : 3 ≤ k) : Moves k fun c => stepPiece k d t c :=
  (((moves_advance (r := k - 2 - d) (by omega) (by omega)).comp (moves_exc (by omega))).comp (moves_w3 hk t))

theorem moves_walk {k : Nat} (hk : 3 ≤ k) : ∀ w : List (Nat × Nat), Moves k fun c => walkWordFast k w c
  | [] => Moves.id k
  | (_, _) :: w => (moves_step hk).comp (moves_walk hk w)

/-- The letters of `c` at the places given by the shifts `sh`. -/
def act (sh : List Nat) (c : Nat) : Nat := sh.foldl (fun a s => a * 16 + (c >>> s) % 16) 0

theorem foldl_map_code (f : Nat → Nat) (g : Nat → Nat) (l : List Nat) (h : ∀ a ∈ l, f a = g a) (x : Nat) :
    l.foldl (fun a s => a * 16 + f s) x = (l.map g).foldl (fun a s => a * 16 + s) x := by
  induction l generalizing x with
  | nil => rfl
  | cons a l ih =>
    simp only [List.foldl_cons, List.map_cons]
    rw [h a (by simp), ih fun b hb => h b (by simp [hb])]

theorem code_digit {k : Nat} : ∀ (v : List Nat), v.length = k → (∀ a ∈ v, a < 16) → ∀ s, 1 ≤ s → s ≤ k →
    (code v >>> (4 * (k - s))) % 16 = v.getD (s - 1) 0 := by
  intro v hv hd s h1 h2
  have e : v = v.take (s - 1) ++ (v.getD (s - 1) 0) :: v.drop s := by
    have h3 : s - 1 < v.length := by omega
    have h4 := List.take_append_drop (s - 1) v
    rw [List.drop_eq_getElem_cons h3, show s - 1 + 1 = s by omega] at h4
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h3]; exact h4.symm
  have hx : v.getD (s - 1) 0 < 16 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
    exact hd _ (List.getElem_mem _)
  have hl : code (v.drop s) < 16 ^ (k - s) := by
    have := code_lt (v.drop s) fun a ha => hd a (List.mem_of_mem_drop ha)
    simpa [hv] using this
  generalize v.getD (s - 1) 0 = x at *
  have hlen : (v.drop s).length = k - s := by simp [hv]
  rw [e, code_append, code_cons, hlen, List.length_cons, hlen, Nat.shiftRight_eq_div_pow, Nat.pow_mul,
    show (2 : Nat) ^ 4 = 16 by norm_num, pow_succ]
  have h5 : code (v.take (s - 1)) * (16 ^ (k - s) * 16) + (x * 16 ^ (k - s) + code (v.drop s)) =
      code (v.drop s) + 16 ^ (k - s) * (code (v.take (s - 1)) * 16 + x) := by ring
  rw [h5, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hl]
  omega

/-- The table of a rearrangement is read off from its effect on `1 2 … k`. -/
theorem Moves.eq_act {k : Nat} (hk15 : k ≤ 15) {F : Nat → Nat} (hF : Moves k F) {sg : List Nat}
    (hl : sg.length = k) (hs : ∀ s ∈ sg, 1 ≤ s ∧ s ≤ k) (h : F (idc k) = code sg)
    {v : List Nat} (hv : v.length = k) (hd : ∀ a ∈ v, a < 16) :
    F (code v) = act (sg.map fun s => 4 * (k - s)) (code v) := by
  obtain ⟨G, a, b, c⟩ := hF
  have hu : (List.range' 1 k).length = k := by simp
  have hum : ∀ x ∈ List.range' 1 k, x < 16 := by intro x hx; simp at hx; omega
  have h1 : G (List.range' 1 k) = sg := by
    refine code_inj _ _ (by rw [(a _ hu).1, hl]) (fun x hx => hum x ((a _ hu).2 x hx)) (fun x hx => by have := hs x hx; omega) ?_
    rw [← b _ hu hum, ← h, idc_code]
  have h2 : v = (List.range' 1 k).map fun i => v.getD (i - 1) 0 := by
    apply List.ext_getElem (by simp [hv])
    intro i hi _
    simp [List.getElem?_eq_getElem hi]
  rw [b v hv hd]
  conv_lhs => rw [h2, c _ _ hu, h1]
  unfold act code
  rw [List.foldl_map, List.foldl_map]
  have : ∀ (l : List Nat) (x : Nat), (∀ s ∈ l, 1 ≤ s ∧ s ≤ k) →
      l.foldl (fun x y => x * 16 + v.getD (y - 1) 0) x =
      l.foldl (fun x y => x * 16 + (S.code v >>> (4 * (k - y))) % 16) x := by
    intro l
    induction l with
    | nil => intro _ _; rfl
    | cons y l ih =>
      intro x hy
      simp only [List.foldl_cons]
      rw [code_digit v hv hd y (hy y (by simp)).1 (hy y (by simp)).2, ih _ fun s hs => hy s (by simp [hs])]
  exact this sg 0 hs

end SuperpermLowerBounds.Tropic.GapA
