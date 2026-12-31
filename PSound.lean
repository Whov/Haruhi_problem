import PCheck

/-! A closed start cannot be part of a counter-example. -/
namespace Priced
open CoverToChains CoverToChains.Concrete CoverToChains.Concrete.Replay
open Replay8 S8Blue.Words SuperpermLowerBounds Hunter PreimageChain IntervalBound PricedBridge
open W (vertexCode)

theorem apart_symm {a b : Vtx 8} (h : apart a b) : apart b a := fun k => h k.symm

theorem sumTo_eq (f : Nat → Int) (n : Nat) (a : Int) : sumTo f n a = a + ((List.range n).map f).sum := by
  induction n generalizing a with
  | zero => simp [sumTo]
  | succ n ih => rw [sumTo, ih, List.range_succ]; simp; ring

theorem size_fold (l : List Nat) (f : Nat → Nat) (s : ByteArray) :
    (l.foldl (fun s i => put s (f i) 0) s).size = s.size := by
  induction l generalizing s with
  | nil => rfl
  | cons a t ih => rw [List.foldl_cons, ih, size_put]

theorem size_drop (S : Net) (p : Trail) (s : ByteArray) : (drop S p s).size = s.size := by
  induction p generalizing s with
  | nil => rfl
  | cons a t ih => obtain ⟨y,e⟩ := a; rw [drop, ih, size_fold]

theorem look_put_self (s : ByteArray) (i : Nat) : look (put s i 0) i = 0 := by
  unfold look put
  by_cases h : i < s.size
  · simp only [dif_pos h]
    split
    · simp [ByteArray.set, ByteArray.getElem_eq_getElem_data]
    · rfl
  · simp only [dif_neg h]

theorem fold_zero {l : List Nat} {f : Nat → Nat} {s : ByteArray} {j : Nat} (h : look s j = 0) :
    look (l.foldl (fun s i => put s (f i) 0) s) j = 0 := by
  induction l generalizing s with
  | nil => exact h
  | cons a t ih =>
    rw [List.foldl_cons]
    apply ih
    by_cases e : f a = j
    · rw [e]; exact look_put_self s j
    · rw [look_put_ne e]; exact h

theorem fold_look {l : List Nat} {f : Nat → Nat} {s : ByteArray} {j : Nat} :
    (∀ i ∈ l, f i ≠ j) → look (l.foldl (fun s i => put s (f i) 0) s) j = look s j := by
  induction l generalizing s with
  | nil => intro _; rfl
  | cons a t ih =>
    intro h
    rw [List.foldl_cons, ih (fun i hi => h i (by simp [hi])), look_put_ne (h a (by simp))]

theorem fold_hit {l : List Nat} {f : Nat → Nat} {s : ByteArray} {i : Nat} (hi : i ∈ l) :
    look (l.foldl (fun s i => put s (f i) 0) s) (f i) = 0 := by
  induction l generalizing s with
  | nil => simp at hi
  | cons a t ih =>
    rw [List.foldl_cons]
    rcases List.mem_cons.mp hi with rfl|h
    · exact fold_zero (look_put_self _ _)
    · exact ih h

theorem drop_zero {S : Net} {p : Trail} {s : ByteArray} {j : Nat} (h : look s j = 0) :
    look (drop S p s) j = 0 := by
  induction p generalizing s with
  | nil => exact h
  | cons a t ih => obtain ⟨y,e⟩ := a; rw [drop]; exact ih (fold_zero h)

theorem blk_at {x : R} (sz : x.len ≤ 7) {i : Nat} (hi : i < x.len) :
    at' netF.blk (7*idx x.entry+i) = cls (tau2V^[i] x.entry) := by
  have := fwd.blk_ok x sz i (by rw [fwd.len_ok]; exact hi)
  rw [show at' netF.blk (7*idx x.entry+i) = _ from this]
  simp [fwd, NRow.entries]

theorem drop_used {P : List R} (sz : ∀ x ∈ P, x.len ≤ 7) {s : ByteArray} {v : Vtx 8}
    (hv : v ∈ rowsEntries P) : look (drop netF (enc P) s) (cls v) = 0 := by
  induction P generalizing s with
  | nil => simp [rowsEntries] at hv
  | cons x t ih =>
    have e : rowsEntries (x::t) = x.entries ++ rowsEntries t := by simp [rowsEntries]
    rw [e, List.mem_append] at hv
    simp only [enc, List.map_cons, drop]
    rcases hv with h|h
    · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h
      apply drop_zero
      rw [← blk_at (sz x (by simp)) (List.mem_range.mp hi)]
      exact fold_hit (f := fun i => at' netF.blk (7*idx x.entry+i)) hi
    · exact ih (fun y hy => sz y (by simp [hy])) h

theorem drop_free (ok : numbersOK = true) {P : List R} (sz : ∀ x ∈ P, x.len ≤ 7) {s : ByteArray} {v : Vtx 8}
    (hv : ∀ a ∈ rowsEntries P, apart a v) : look (drop netF (enc P) s) (cls v) = look s (cls v) := by
  induction P generalizing s with
  | nil => rfl
  | cons x t ih =>
    have e : rowsEntries (x::t) = x.entries ++ rowsEntries t := by simp [rowsEntries]
    rw [e] at hv
    simp only [enc, List.map_cons, drop]
    refine (ih (fun y hy => sz y (by simp [hy])) (fun a ha => hv a (by simp [ha]))).trans ?_
    apply fold_look (f := fun i => at' netF.blk (7*idx x.entry+i))
    intro i hi
    have hi := List.mem_range.mp hi
    rw [blk_at (sz x (by simp)) hi]
    exact cls_ne (hv _ (List.mem_append_left _ (W.blocks hi))) (cls_lt ok _)

theorem follows_of_chain {d : Dir} {x : R} {t : List R} (h : List.IsChain d.link (x::t)) : Follows d x t := by
  induction t generalizing x with
  | nil => trivial
  | cons y s ih =>
    rw [List.isChain_cons_cons] at h
    exact ⟨h.1, ih h.2⟩

theorem chain_of_seams {L : List R} (h : ∀ t ∈ seams edge L, t = 3) :
    List.IsChain (fun x y => edge x y = 3) L := by
  induction L with
  | nil => simp
  | cons x t ih =>
    cases t with
    | nil => simp
    | cons y s =>
      rw [seams] at h
      rw [List.isChain_cons_cons]
      exact ⟨h _ (by simp), ih (fun z hz => h z (by simp [hz]))⟩

theorem entries_cat (A B : List R) : rowsEntries (A ++ B) = rowsEntries A ++ rowsEntries B := by
  simp [rowsEntries]

theorem entries_perm {A B : List R} (h : A.Perm B) : (rowsEntries A).Perm (rowsEntries B) :=
  h.flatMap_right _

theorem entries_sub {A B : List R} (h : A.Sublist B) : (rowsEntries A).Sublist (rowsEntries B) :=
  h.flatMap _

theorem total_append (f : R → Int) (A B : List R) : total' f (A ++ B) = total' f A + total' f B := by
  simp [total']

theorem closed_spec {q : Nat} {more : Bool} {A₀ B₀ : Int} {c : Cert} {y₀ e₀ y e : Nat} {t : Trail}
    (h₁ : c.path = (y₀,e₀)::t) (h₂ : c.path.getLast? = some (y,e)) (yes : closed q more A₀ B₀ c = true)
    {s : ByteArray} (hs : s = drop netF c.path c.prices) {κ base : Int} (hκ : κ = 7*c.B - c.A) (hb : base = (c.base:Int)) :
    1 ≤ q ∧ 0 ≤ κ ∧ 0 ≤ c.G ∧ 0 ≤ c.L ∧
    0 ≤ sumTo (gainAt base s) 5040 0 + κ * (q - 771) + κ * c.path.length - c.L - (q-1) * c.G - 1 ∧
    (more = true → c.G ≤ κ) ∧ 1 ≤ e ∧ e₀ = 7 ∧ c.prices.size = 5040 ∧
    (∀ i < 5040, look c.prices i ≠ 0 ∧ 0 ≤ gain base (look c.prices i)) ∧
    (∀ i < bk.words.size, fairAt base κ s i = true) ∧
    (c.base ≤ 1000 ∧ κ + c.G ≤ 1000000 ∧
      bad (gapFast64 packF c.base.toUInt64 κ.toNat.toUInt64 (κ + c.G).toNat.toUInt64 720 bk.words.size s) = false) ∧
    bad (sideScan netB base (-κ) c.G c.L true A₀ B₀ 720 y₀ s) = false ∧
    bad (sideScan netF base (-κ) c.G
      (sumTo (gainAt base s) 5040 0 + κ * (q - 771) + κ * c.path.length - c.L - (q-1) * c.G - 1)
      false 0 0 720 (at' netF.lst (7*y+(e-1))) s) = false := by
  subst hs; subst hκ; subst hb
  unfold closed closedN at yes
  dsimp only at yes
  split at yes
  · next a b t' c' d' p1 p2 =>
    rw [h₁] at p1
    rw [h₂] at p2
    injection p1 with p1 p1'
    injection p1 with i1 i2
    injection p2 with p2
    injection p2 with i3 i4
    subst i1; subst i2; subst i3; subst i4
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at yes
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨y1,y2⟩,y3⟩,y4⟩,y5⟩,y6⟩,y7⟩,y8⟩,y9⟩,y10⟩,y11⟩,ya⟩,yb⟩,y12⟩,y13⟩,y14⟩ := yes
    refine ⟨y1,y2,y3,y4,y5,?_,y7,y8,y9,?_,?_,⟨ya,yb,y12⟩,y13,y14⟩
    · intro m; subst m; simpa using y6
    · intro i hi
      have := List.all_eq_true.mp y10 i (List.mem_range.mpr hi)
      simpa only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] using this
    · intro i hi
      exact List.all_eq_true.mp y11 i (List.mem_range.mpr hi)
  · contradiction

theorem closed_sound (ok : numbersOK = true) {K : List (List R)} (h : Counter K reps)
    {q : Nat} {more : Bool} (hq : if more then q ≤ K.length else K.length = q)
    {A₀ B₀ S : Int} {pre P₀ E : List R} (st : Start K A₀ B₀ S pre (P₀ ++ E))
    {c : Cert} (path : c.path = enc P₀) (yes : closed q more A₀ B₀ c = true) : False := by
  obtain ⟨p,A,B,G,Lo,bs,prices⟩ := c
  simp only at path
  subst path
  obtain ⟨X,Y,hK⟩ := st.mem
  -- the first and the last row of the start
  cases P₀ with
  | nil => simp [closed, closedN, enc] at yes
  | cons x₀ T₀ =>
  obtain ⟨M,z,hz⟩ : ∃ M z, x₀ :: T₀ = M ++ [z] :=
    ⟨_,_,(List.dropLast_append_getLast (List.cons_ne_nil x₀ T₀)).symm⟩
  have lastp : (enc (x₀::T₀)).getLast? = some (idx z.entry, z.len) := by
    rw [hz]; simp [enc]
  have headp : enc (x₀::T₀) = (idx x₀.entry, x₀.len) :: enc T₀ := by simp [enc]
  set P₀ := x₀ :: T₀ with hP
  set s := drop netF (enc P₀) prices with hs
  set κ := 7*B - A with hκ
  set base : Int := (bs:Int) with hbase
  obtain ⟨y1,y2,y3,y4,y5,y6,y7,y8,y9,y10,y11,⟨ya,yb,y12⟩,y13,y14⟩ := closed_spec headp lastp yes hs hκ hbase
  simp only at y3 y4 y5 y6 y9 y10 ya yb y12 y13 y14
  have hx₀ : x₀ = (⟨idVtx 8,7⟩ : R) := by
    obtain ⟨t,ht⟩ := st.head
    rw [hP] at ht
    exact (List.cons.inj ht).1
  -- all rows
  have flat : K.flatten.Perm (P₀ ++ (X.flatten ++ (pre ++ (E ++ Y.flatten)))) := by
    rw [hK]
    simp only [List.flatten_append, List.flatten_cons]
    rw [show X.flatten ++ (pre ++ (P₀ ++ E) ++ Y.flatten) =
      (X.flatten ++ pre) ++ (P₀ ++ (E ++ Y.flatten)) by simp]
    refine (List.perm_append_comm_assoc _ _ _).trans ?_
    simp
  set Rest := X.flatten ++ (pre ++ (E ++ Y.flatten)) with hRest
  have lens : ∀ x ∈ P₀ ++ Rest, 1 ≤ x.len ∧ x.len ≤ 7 := fun x hx => h.lens x (flat.mem_iff.mpr hx)
  have pw : (rowsEntries P₀ ++ rowsEntries Rest).Pairwise apart := by
    rw [← entries_cat]
    exact (entries_perm flat).pairwise h.distinct (fun a => apart_symm a)
  rw [List.pairwise_append] at pw
  have size : s.size = 5040 := by rw [hs, size_drop]; exact y9
  have freeOf : ∀ v, (∀ a ∈ rowsEntries P₀, apart a v) → look s (cls v) ≠ 0 := by
    intro v hv
    rw [hs, drop_free ok (fun x hx => (lens x (by simp [hx])).2) hv]
    exact (y10 (cls v) (cls_lt ok v)).1
  have looseOf : ∀ M : List R, M.Sublist Rest → Loose s (fun _ => False) M := by
    intro M sub
    refine ⟨fun x hx => lens x (List.mem_append_right _ (sub.subset hx)), ?_, fun _ _ _ _ _ f => f.elim,
      pw.2.1.sublist (entries_sub sub)⟩
    intro x hx a ha
    apply freeOf
    intro b hb
    exact pw.2.2 b hb a (List.mem_flatMap.mpr ⟨x,sub.subset hx,ha⟩)
  have links : ∀ L ∈ K, List.IsChain (fun x y => edge x y = 3) L := fun L hL => chain_of_seams (h.links L hL).2
  let sc := score base (-κ) s
  -- every stretch of the rest scores at most G
  have gap : ∀ M : List R, M.Sublist Rest → List.IsChain (fun x y => edge x y = 3) M → total' sc M ≤ G := by
    intro M sub ch
    obtain ⟨u,v,e,le,up,_⟩ := last_minimum (M.map sc)
    obtain ⟨a,b,rfl,rfl,rfl⟩ := List.map_eq_append_iff.mp e
    refine le_trans le ?_
    have n1 : bs.toUInt64.toNat = bs := by
      show bs % 2^64 = bs
      exact Nat.mod_eq_of_lt (by omega)
    have n2 : κ.toNat.toUInt64.toNat = κ.toNat := by
      show κ.toNat % 2^64 = κ.toNat
      exact Nat.mod_eq_of_lt (by omega)
    have n3 : (κ+G).toNat.toUInt64.toNat = (κ+G).toNat := by
      show (κ+G).toNat % 2^64 = (κ+G).toNat
      exact Nat.mod_eq_of_lt (by omega)
    have k2 : (κ.toNat:Int) = κ := Int.toNat_of_nonneg y2
    have fa := fast_all (S := packF) (G := G) (base := bs.toUInt64) (kap := κ.toNat.toUInt64) (top := (κ+G).toNat.toUInt64)
      (by rw [n1]; exact ya) (pack_ok ok) ⟨rfl,rfl⟩ (suc_lt ok) (by rw [n3]; omega) (by rw [n2,n3]; omega) y3 size y12
      (looseOf b ((List.sublist_append_right a b).trans sub))
    rw [n1, n2, k2] at fa
    apply fa
    · intro y t e
      apply follows_of_chain
      rw [← e]
      exact ch.right_of_append
    · intro a' b' hab ne
      exact up (a'.map sc) (b'.map sc) (by rw [hab, List.map_append]) (by simpa using ne)
  have big : pre ++ (P₀ ++ E) ∈ K := by rw [hK]; simp
  have ch := links _ big
  have chP := ch.right_of_append
  -- the sides
  have away : ∀ x ∈ P₀, ∀ M : List R, M.Sublist Rest → Loose s (fun o => o ∈ x.entries ∨ False) M := by
    intro x hx M sub
    have l := looseOf M sub
    refine ⟨l.lens,l.free,?_,l.pw⟩
    rintro y hy a ha o (ho|ho)
    · exact pw.2.2 o (List.mem_flatMap.mpr ⟨x,hx,ho⟩) a (List.mem_flatMap.mpr ⟨y,sub.subset hy,ha⟩)
    · exact ho.elim
  have subE : E.Sublist Rest := by
    rw [hRest]
    exact ((List.sublist_append_left _ _).trans (List.sublist_append_right _ _)).trans (List.sublist_append_right _ _)
  have subPre : pre.Sublist Rest := by
    rw [hRest]
    exact (List.sublist_append_left _ _).trans (List.sublist_append_right _ _)
  have x₀P : x₀ ∈ P₀ := by simp [hP]
  have zP : z ∈ P₀ := by rw [hz]; simp
  have right : total' sc E ≤ sumTo (gainAt base s) 5040 0 + κ * (q-771) + κ * (enc P₀).length - Lo - (q-1)*G - 1 := by
    have w := fwd.lst_ok z (lens z (by simp [zP])).1 (lens z (by simp [zP])).2
    have := side_walk (d := fwd) (down := false) (a₀ := 0) (b₀ := 0) size E (x := z) (z := 0) (u := 0) (O := fun _ => False)
      (lens z (by simp [zP])).1
      (by unfold sideScan at y14; rw [show at' netF.lst (7*idx z.entry+(z.len-1)) = idx (fwd.last z) from w] at y14; exact y14)
      (fun _ _ _ => rfl) (away z zP E subE)
      (by
        apply follows_of_chain
        have : P₀ ++ E = M ++ (z :: E) := by rw [hz]; simp
        rw [this] at chP
        exact chP.right_of_append)
      (by intro f; exact absurd f (by decide))
      (by
        intro a b hab
        subst hab
        have c1 := chP.right_of_append
        exact gap b ((List.sublist_append_right a b).trans subE) c1.right_of_append)
      y5
    simpa using this
  have left : total' sc pre ≤ Lo := by
    have lo : Loose s (fun o => o ∈ x₀.entries ∨ False) pre.reverse := by
      have l := away x₀ x₀P pre subPre
      refine ⟨fun x hx => l.lens x (List.mem_reverse.mp hx), fun x hx => l.free x (List.mem_reverse.mp hx),
        fun x hx => l.away x (List.mem_reverse.mp hx), ?_⟩
      exact (entries_perm (List.reverse_perm pre)).symm.pairwise l.pw (fun a => apart_symm a)
    have := side_walk (d := bwd) (down := true) (a₀ := A₀) (b₀ := B₀) size pre.reverse (x := x₀) (z := 0) (u := 0) (O := fun _ => False)
      (lens x₀ (by simp [x₀P])).1 y13 (fun _ _ _ => rfl) lo
      (by
        apply follows_of_chain
        have : (pre ++ [x₀]).reverse = x₀ :: pre.reverse := by simp
        rw [← this]
        have c1 : List.IsChain (fun x y => edge x y = 3) (pre ++ [x₀]) := by
          have : pre ++ (P₀ ++ E) = (pre ++ [x₀]) ++ (T₀ ++ E) := by rw [hP]; simp
          rw [this] at ch
          exact ch.left_of_append
        exact List.isChain_reverse.mpr c1)
      (by
        intro _ a b hab ne
        have e : pre = b.reverse ++ a.reverse := by rw [← List.reverse_append, ← hab, List.reverse_reverse]
        have := st.down _ _ e
        have r : total' (plain A₀ B₀) a.reverse = total' (plain A₀ B₀) a := by simp [total', List.sum_reverse]
        rw [r] at this
        rw [Int.zero_add]
        exact this)
      (by
        intro a b hab
        have e : pre = b.reverse ++ a.reverse := by rw [← List.reverse_append, ← hab, List.reverse_reverse]
        have r : total' sc b.reverse = total' sc b := by simp [total', List.sum_reverse]
        change total' sc b ≤ G
        rw [← r]
        have c1 := ch.left_of_append
        rw [e] at c1 subPre
        exact gap _ ((List.sublist_append_left _ _).trans subPre) c1.left_of_append)
      y4
    have r : total' sc pre.reverse = total' sc pre := by simp [total', List.sum_reverse]
    rw [Int.zero_add] at this
    rw [← r]
    exact this
  -- the start itself
  have mid : total' sc P₀ = -κ * P₀.length := by
    have : ∀ Q : List R, (∀ x ∈ Q, x ∈ P₀) → total' sc Q = -κ * Q.length := by
      intro Q
      induction Q with
      | nil => intro _; simp [total']
      | cons x t ih =>
        intro hQ
        have z0 : (x.entries.map (worthOf base s)).sum = 0 := by
          apply List.sum_eq_zero
          intro w hw
          obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hw
          unfold worthOf
          rw [if_pos]
          exact drop_used (fun x hx => (lens x (by simp [hx])).2) (List.mem_flatMap.mpr ⟨x,hQ x (by simp),ha⟩)
        have := ih (fun y hy => hQ y (by simp [hy]))
        simp only [total', List.map_cons, List.sum_cons, List.length_cons] at this ⊢
        rw [this]
        simp only [sc, score, z0]
        push_cast; ring
    exact this P₀ (fun _ h => h)
  -- the target
  have gn : ∀ v, 0 ≤ worthOf base s v := by
    intro v
    unfold worthOf
    split
    · exact le_refl _
    · next ne =>
      have e : look s (cls v) = look prices (cls v) := by
        rw [hs]
        by_contra bad
        apply ne
        have : ¬ ∀ a ∈ rowsEntries P₀, apart a v := fun hv => bad
          (drop_free ok (fun x hx => (lens x (by simp [hx])).2) hv)
        push_neg at this
        obtain ⟨a,ha,k⟩ := this
        unfold apart at k
        rw [not_not] at k
        rw [hs, ← cls_rot ok k]
        exact drop_used (fun x hx => (lens x (by simp [hx])).2) ha
      rw [e]
      exact (y10 (cls v) (cls_lt ok v)).2
  have fairAll : ∀ v : Vtx 8, ((List.range 6).map fun j => worthOf base s (tau2V^[j] v)).sum ≤ κ := by
    intro v
    have := of_decide_eq_true (y11 (idx v) (code_idx v).2)
    rw [sumTo_eq, Int.zero_add] at this
    refine le_trans (le_of_eq ?_) this
    congr 1
    apply List.map_congr_left
    intro j hj
    have hj := List.mem_range.mp hj
    have := blk_at (x := ⟨v,7⟩) (le_refl _) (i := j) (by simp; omega)
    unfold gainAt
    simp only at this
    rw [this]
    rfl
  have bp : BlockPrice (worthOf base s) := by
    intro a b k
    unfold worthOf
    rw [cls_rot ok k]
  have fair : Fair Solo Pair (fun x : R => (x.entries.map (worthOf base s)).sum) κ := by
    have ent : ∀ x : R, x.entries.map (worthOf base s) = (List.range x.len).map fun j => worthOf base s (tau2V^[j] x.entry) := by
      intro x; simp only [NRow.entries, List.map_map, Function.comp_def]
    refine ⟨y2,?_,?_⟩
    · intro x hx
      dsimp only
      rw [ent]
      refine le_trans ?_ (fairAll x.entry)
      have : List.range 6 = List.range x.len ++ (List.range (6-x.len)).map (x.len + ·) := by
        rw [← List.range_add, Nat.add_sub_cancel' hx]
      rw [this, List.map_append, List.sum_append]
      have : 0 ≤ (((List.range (6-x.len)).map (x.len + ·)).map fun j => worthOf base s (tau2V^[j] x.entry)).sum := by
        apply List.sum_nonneg
        intro w hw
        obtain ⟨j,_,rfl⟩ := List.mem_map.mp hw
        exact gn _
      omega
    · intro x y hx
      obtain ⟨hl,he⟩ := hx
      dsimp only
      rw [ent, ent]
      refine le_trans ?_ (fairAll x.entry)
      have : List.range 6 = List.range x.len ++ ((List.range (6-x.len-y.len)).map (x.len + ·) ++
          (List.range y.len).map ((6 - y.len) + ·)) := by
        have e1 : List.range 6 = List.range (6-y.len) ++ (List.range y.len).map ((6-y.len) + ·) := by
          rw [← List.range_add]; congr 1; omega
        have e2 : List.range (6-y.len) = List.range x.len ++ (List.range (6-x.len-y.len)).map (x.len + ·) := by
          rw [← List.range_add]; congr 1; omega
        rw [← List.append_assoc, ← e2, ← e1]
      rw [this, List.map_append, List.map_append, List.sum_append, List.sum_append]
      have n : 0 ≤ (((List.range (6-x.len-y.len)).map (x.len + ·)).map fun j => worthOf base s (tau2V^[j] x.entry)).sum := by
        apply List.sum_nonneg
        intro w hw
        obtain ⟨j,_,rfl⟩ := List.mem_map.mp hw
        exact gn _
      have m : ((List.range y.len).map ((6 - y.len) + ·)).map (fun j => worthOf base s (tau2V^[j] x.entry)) =
          (List.range y.len).map fun j => worthOf base s (tau2V^[j] y.entry) := by
        rw [List.map_map]
        apply List.map_congr_left
        intro j _
        simp only [Function.comp_def]
        rw [he, ← Function.iterate_add_apply, Nat.add_comm j]
      rw [m]
      omega
  have tot := counter_score h (worthOf base s) bp κ fair
  rw [reps_sum ok (fun i => gainAt base s i) |> (show (reps.map (worthOf base s)).sum = _ from ·)] at tot
  -- the other chains
  have others : ∀ Z : List (List R), (∀ x ∈ Z, x ∈ K ∧ x.Sublist Rest) → (Z.map (total' sc)).sum ≤ Z.length * G := by
    intro Z
    induction Z with
    | nil => intro _; simp
    | cons x t ih =>
      intro hZ
      have := ih (fun y hy => hZ y (by simp [hy]))
      have g := gap x (hZ x (by simp)).2 (links x (hZ x (by simp)).1)
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      push_cast
      rw [add_mul, one_mul]
      omega
  have ox := others X (fun x hx => ⟨by rw [hK]; simp [hx], by
    rw [hRest]; exact (List.sublist_flatten_of_mem hx).trans (List.sublist_append_left _ _)⟩)
  have oy := others Y (fun x hx => ⟨by rw [hK]; simp [hx], by
    rw [hRest]
    exact (((List.sublist_flatten_of_mem hx).trans (List.sublist_append_right _ _)).trans
      (List.sublist_append_right _ _)).trans (List.sublist_append_right _ _)⟩)
  have cnt : (K.length:Int) = X.length + Y.length + 1 := by rw [hK]; simp; ring
  have sumK : (K.map fun x => total' (fun y => -κ + (y.entries.map (worthOf base s)).sum) x).sum =
      (X.map (total' sc)).sum + (total' sc pre + (total' sc P₀ + total' sc E)) + (Y.map (total' sc)).sum := by
    change (K.map (total' sc)).sum = _
    rw [hK, List.map_append, List.map_cons, List.sum_append, List.sum_cons, total_append, total_append]
    ring
  rw [sumK, mid] at tot
  rw [sumTo_eq] at right
  have el : (enc P₀).length = P₀.length := by simp [enc]
  rw [el] at right
  have all : (X.length:Int) * G + Y.length * G = (K.length - 1) * G := by rw [cnt]; ring
  have extra : κ * (q - 771) - (q-1) * G ≤ κ * (K.length - 771) - (K.length - 1) * G := by
    cases more with
    | false =>
      have : K.length = q := by simpa using hq
      rw [this]
    | true =>
      have hq' : q ≤ K.length := by simpa using hq
      have gk : G ≤ κ := y6 rfl
      have d : (0:Int) ≤ (K.length:Int) - q := by omega
      nlinarith [mul_nonneg d (sub_nonneg.mpr gk)]
  have e0 : (0:Int) + ((List.range 5040).map (gainAt base s)).sum = ((List.range 5040).map fun i => gainAt base s i).sum := by
    rw [Int.zero_add]
  rw [e0] at right
  linarith

end Priced
