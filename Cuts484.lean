import Grammar483
namespace Cuts484
open Window482 Grammar483

def Binary (s : Tariff) (x : Token) :=
  x.d = 2 ∧ x.mode = 4 ∧ (x.m = s.n-4 ∨ x.m = s.n-5)
def Nonstandard (x : Token) := x.d = 2 ∧ x.mode ≠ 4 ∧ 0 < x.m

-- Only full macros must obey these transitions. The final partial
-- fragment is accounted for separately.
def Pair (s : Tariff) (x y : Token) : Prop :=
  ((Binary s x ∨ Short s x ∨ Extra s x) → ¬ Extra s y) ∧
  (x.d = 0 → y.m = 0 ∧ ((x.m = 0 ∧ 2 ≤ y.d) ∨ (x.m ≤ s.n-3 ∧ 3 ≤ y.d))) ∧
  (x.d = 1 → 0 < x.m → y.m = 0 ∧ 2 ≤ y.d) ∧
  (Nonstandard x → y.d ≤ 2 → y.m = 0)

def Triple (x y z : Token) : Prop :=
  Nonstandard x → y.d = 0 → z.m = 0 ∧ 2 ≤ z.d

def Well (s : Tariff) (xs : List Token) : Prop :=
  (∀ x ∈ xs, 0 ≤ x.m ∧ x.valid s) ∧
  (∀ a x y b, xs = a++x::y::b → Pair s x y) ∧
  (∀ a x y z b, xs = a++x::y::z::b → Triple x y z)

theorem well_suffix {s xs ys} (h : Well s xs) (hy : ys <:+ xs) : Well s ys := by
  obtain ⟨p,rfl⟩ := hy
  refine ⟨fun x hx => h.1 x (List.mem_append_right _ hx),?_,?_⟩
  · intro a x y b he
    exact h.2.1 (p++a) x y b (by rw [he,List.append_assoc])
  · intro a x y z b he
    exact h.2.2 (p++a) x y z b (by rw [he,List.append_assoc])

def NoExtraHead (s : Tariff) : List Token → Prop
  | [] => True
  | x::_ => ¬ Extra s x

-- If an ordinary payment has an overfull successor, consume it
-- immediately. The pair rule excludes a second overfull successor.
theorem extend_ordinary {s xs pre rest} (hw : Well s xs)
    (he : xs = pre++rest) (hp : Ordinary s pre) :
    ∃ pay tail, xs = pay++tail ∧ pay ≠ [] ∧ Payment s pay ∧ NoExtraHead s tail := by
  classical
  have hn : pre ≠ [] := by cases hp <;> simp
  cases rest with
  | nil => exact ⟨pre,[],he,hn,.other pre hp,trivial⟩
  | cons x rs =>
    by_cases hx : Extra s x
    · refine ⟨pre++[x],rs,?_,by simp,.otherPlus pre x hp hx,?_⟩
      · simpa [List.append_assoc] using he
      · cases rs with
        | nil => trivial
        | cons y r => exact (hw.2.1 pre x y r he).1 (Or.inr (Or.inr hx))
    · exact ⟨pre,x::rs,he,hn,.other pre hp,hx⟩

theorem cut_exit {s x xs} (_hn : 14 ≤ s.n)
    (hw : Well s (x::xs)) (hb : ¬ Binary s x) (he : ¬ Extra s x) :
    (x::xs).length ≤ 2 ∨
    ∃ pay tail, x::xs = pay++tail ∧ pay ≠ [] ∧ Payment s pay ∧ NoExtraHead s tail := by
  obtain ⟨hm,hm',hd⟩ := hw.1 x (by simp)
  have one (h : Ordinary s [x]) := extend_ordinary hw (pre := [x]) (rest := xs) rfl h
  rcases (show x.d = 0 ∨ x.d = 1 ∨ x.d = 2 ∨ 3 ≤ x.d by omega) with d|d|d|d
  · cases xs with
    | nil => left; simp
    | cons y ys =>
      obtain ⟨hy,h⟩ := (hw.2.1 [] x y ys rfl).2.1 d
      exact Or.inr (extend_ordinary hw (pre := [x,y]) (rest := ys) rfl (.afterZero x y d hy h))
  · by_cases hm0 : x.m = 0
    · exact Or.inr (one (.one x hm0 d))
    · cases xs with
      | nil => left; simp
      | cons y ys =>
        obtain ⟨hy,hy'⟩ := (hw.2.1 [] x y ys rfl).2.2.1 d (by omega)
        exact Or.inr (extend_ordinary hw (pre := [x,y]) (rest := ys) rfl (.afterOne x y d hy hm' hy'))
  · by_cases ht : x.mode = 4
    · have hx : Short s x := by
        refine ⟨d,ht,?_⟩
        have h1 : x.m ≠ s.n-3 := fun hh => he ⟨d,ht,hh⟩
        have h2 : x.m ≠ s.n-4 := fun hh => hb ⟨d,ht,Or.inl hh⟩
        have h3 : x.m ≠ s.n-5 := fun hh => hb ⟨d,ht,Or.inr hh⟩
        omega
      refine Or.inr ⟨[x],xs,rfl,by simp,.short x hx,?_⟩
      cases xs with
      | nil => trivial
      | cons y ys => exact (hw.2.1 [] x y ys rfl).1 (Or.inr (Or.inl hx))
    · by_cases hm0 : x.m = 0
      · exact Or.inr (one (.medium x hm0 d))
      · have hns : Nonstandard x := ⟨d,ht,by omega⟩
        cases xs with
        | nil => left; simp
        | cons y ys =>
          obtain ⟨_,hy',dy⟩ := hw.1 y (by simp)
          by_cases hhigh : 3 ≤ y.d
          · exact Or.inr (extend_ordinary hw (pre := [x,y]) (rest := ys) rfl
              (.afterMediumHeavy x y d hm' hy' hhigh))
          · have hy := (hw.2.1 [] x y ys rfl).2.2.2 hns (by omega)
            by_cases hy0 : y.d = 0
            · cases ys with
              | nil => left; simp
              | cons z zs =>
                obtain ⟨hz,hz'⟩ := hw.2.2 [] x y z zs rfl hns hy0
                exact Or.inr (extend_ordinary hw (pre := [x,y,z]) (rest := zs) rfl
                    (.afterMediumZero x y z d hm' hy hy0 hz hz'))
            · exact Or.inr (extend_ordinary hw (pre := [x,y]) (rest := ys) rfl
                (.afterMedium x y d hm' hy (by omega) (by omega)))
  · exact Or.inr (one (.heavy x hm' d))

def Stop (s : Tariff) : List Token → Prop
  | [] => True
  | x::_ => ¬ Binary s x ∧ ¬ Extra s x

theorem split_run {s xs} (hw : Well s xs) (hh : NoExtraHead s xs) :
    ∃ r rest, xs = r++rest ∧ (∀ x ∈ r, Binary s x) ∧ Stop s rest := by
  classical
  induction xs with
  | nil => exact ⟨[],[],rfl,by simp,trivial⟩
  | cons x xs ih =>
    by_cases hb : Binary s x
    · have hnext : NoExtraHead s xs := by
        cases xs with
        | nil => trivial
        | cons y ys => exact (hw.2.1 [] x y ys rfl).1 (Or.inl hb)
      obtain ⟨r,rest,hr,hb',hstop⟩ :=
        ih (well_suffix hw ⟨[x],rfl⟩) hnext
      exact ⟨x::r,rest,by rw [hr];rfl,by simpa [hb] using hb',hstop⟩
    · exact ⟨[],x::xs,rfl,by simp,⟨hb,hh⟩⟩

def RunCap (s : Tariff) (xs : List Token) :=
  ∀ a r b, xs = a++r++b → (∀ x ∈ r, Binary s x) →
    (r.map (Token.score s)).sum ≤ s.run

theorem runCap_suffix {s xs ys} (h : RunCap s xs) (hy : ys <:+ xs) :
    RunCap s ys := by
  obtain ⟨p,rfl⟩ := hy
  intro a r b he hr
  exact h (p++a) r b (by simp [he,List.append_assoc]) hr

-- 'fin' holds only the optional trailing partial piece. The scanner
-- consumes disjoint departures, and a truncated departure is at most
-- two full macros, leaving at most three pieces when 'fin' is attached.
theorem parse {s} (hn : 14 ≤ s.n) (xs fin : List Token)
    (hw : Well s xs) (hh : NoExtraHead s xs) (hc : RunCap s xs)
    (hf : fin.length ≤ 1) (hv : ∀ x ∈ fin, x.valid s) :
    Partition s (xs++fin) := by
  obtain ⟨r,rest,he,hr,hstop⟩ := split_run hw hh
  have hscore := hc [] r rest (by simpa using he) hr
  have hrest : Well s rest := well_suffix hw ⟨r,he.symm⟩
  cases rest with
  | nil =>
    rw [he]
    simpa using Partition.terminal r fin hscore (by omega) hv
  | cons x rs =>
    rcases cut_exit hn hrest hstop.1 hstop.2 with hterm | ⟨pay,tail,hcut,hne,hp,ht⟩
    · rw [he,List.append_assoc]
      refine Partition.terminal r (x::rs++fin) hscore ?_ ?_
      · rw [List.length_append]; omega
      · intro y hy
        rcases List.mem_append.mp (show y ∈ (x::rs)++fin from hy) with h | h
        · exact (hrest.1 y h).2
        · exact hv y h
    · have htail : tail <:+ xs := ⟨r++pay,by rw [he,hcut,List.append_assoc]⟩
      have hlt : tail.length < xs.length := by
        have hpos := List.length_pos_iff.mpr hne
        rw [he,hcut]
        simp only [List.length_append]
        omega
      have hi := parse hn tail fin (well_suffix hw htail) ht
        (runCap_suffix hc htail) hf hv
      rw [he,hcut]
      simpa [List.append_assoc] using Partition.step r pay (tail++fin) hscore hp hi
termination_by xs.length

theorem window {s} (hs : Rates s) (ss : Small s) (he : EndpointFits s)
    (xs fin : List Token) (hw : Well s xs) (hc : RunCap s xs)
    (hf : fin.length ≤ 1) (hv : ∀ x ∈ fin, x.valid s) :
    2*s.q*steps (xs++fin) + 2*s.q*(s.n-4) -
      (s.q*(s.n-3)-s.c)*deficits (xs++fin) ≤ s.q*150 := by
  classical
  have cap : 0 ≤ s.extra := hs.2.2.2.2.1
  cases xs with
  | nil =>
    simpa using normalized_window hs ss he
      (parse ss.1 [] fin hw trivial hc hf hv) [] (by simpa using cap)
  | cons x rest =>
    by_cases hx : Extra s x
    · have hnext : NoExtraHead s rest := by
        cases rest with
        | nil => trivial
        | cons y ys => exact (hw.2.1 [] x y ys rfl).1 (Or.inr (Or.inr hx))
      have hsub : rest <:+ x::rest := ⟨[x],rfl⟩
      simpa using normalized_window hs ss he
        (parse ss.1 rest fin (well_suffix hw hsub) hnext (runCap_suffix hc hsub) hf hv)
        [x] (by simp [overfull hx])
    · simpa using normalized_window hs ss he
        (parse ss.1 (x::rest) fin hw hx hc hf hv) [] (by simpa using cap)

#print axioms window
#print axioms parse
#print axioms cut_exit
#print axioms well_suffix
end Cuts484
