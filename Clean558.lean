import Ledger558
namespace Chart558
def row (n : Nat) (cells : List Bool) (r o : Nat) : Nat :=
    (((cells.take r).map (digitLength (n-2))).sum) + o
def address (n : Nat) (cells : List Bool) (r o s i : Nat) : Nat :=
    (cells.take r).foldr (step n) (index n o s i)
def Clean (n : Nat) (w : List Bool) : Prop :=
    ∀ (a b oa ob sa sb : Nat) (u v : Bool),
      w[a]? = some u → w[b]? = some v →
      occupied n u oa sa → occupied n v ob sb →
      row n w a oa < row n w b ob →
      ¬ ∀ i : Fin (n+1), address n w a oa sa i.val = address n w b ob sb i.val

/-- Turn the compact certificates into an exclusion for the literal chart
    language. This lemma uses neither a finite alphabet search nor a fixed n. -/
theorem excluded (n : Nat) (w : List Bool) (a b oa ob sa sb : Nat) (u v : Bool)
    (p q : List (Nat × Bool))
    (ha : w.take a=p.flatMap expand) (hb : w.take b=q.flatMap expand)
    (hu : w[a]?=some u) (hv : w[b]?=some v)
    (h1 : occupied n u oa sa) (h2 : occupied n v ob sb)
    (hlt : rowCost (n-2) p+oa < rowCost (n-2) q+ob)
    (h : ∀ i : Fin (n+1), raw n p (index n oa sa i.val)=raw n q (index n ob sb i.val)) :
    ¬ Clean n w := by
  intro H
  apply H a b oa ob sa sb u v hu hv h1 h2
  · simpa only [row,ha,hb,rowCost_spec] using hlt
  · intro i
    simpa only [address,ha,hb,expand_eval] using h i
#print axioms excluded
end Chart558

namespace Chart558
theorem clean_suffix (n : Nat) (pre w : List Bool) (h : Clean n (pre++w)) :
    Clean n w := by
  intro a b oa ob sa sb u v ha hb hu hv ho H
  let k := pre.length
  have bit (r : Nat) (t : Bool) (ht : w[r]?=some t) :
      (pre++w)[k+r]?=some t := by
    rw [List.getElem?_append_right (by simp [k]), Nat.add_sub_cancel_left]
    exact ht
  have take (r : Nat) : (pre++w).take (k+r)=pre++w.take r := by
    simpa [k] using List.take_length_add_append (l₁:=pre) (l₂:=w) r
  have ord : row n (pre++w) (k+a) oa < row n (pre++w) (k+b) ob := by
    simp only [row,take,List.map_append,List.sum_append]
    unfold row at ho
    omega
  apply h (k+a) (k+b) oa ob sa sb u v (bit a u ha) (bit b v hb) hu hv ord
  intro i
  simp only [address,take,List.foldr_append]
  exact congrArg (pre.foldr (step n)) (H i)

theorem clean_prefix (n : Nat) (w post : List Bool) (h : Clean n (w++post)) :
    Clean n w := by
  intro a b oa ob sa sb u v ha hb hu hv ho H
  have hal : a < w.length := (List.getElem?_eq_some_iff.mp ha).1
  have hbl : b < w.length := (List.getElem?_eq_some_iff.mp hb).1
  have ha' : (w++post)[a]?=some u := by rwa [List.getElem?_append_left hal]
  have hb' : (w++post)[b]?=some v := by rwa [List.getElem?_append_left hbl]
  have atake : (w++post).take a=w.take a := List.take_append_of_le_length (Nat.le_of_lt hal)
  have btake : (w++post).take b=w.take b := List.take_append_of_le_length (Nat.le_of_lt hbl)
  exact h a b oa ob sa sb u v ha' hb' hu hv
    (by simpa only [row,atake,btake] using ho)
    (by simpa only [address,atake,btake] using H)

#print axioms clean_suffix
#print axioms clean_prefix
end Chart558

namespace Chart558
def bare (g : Nat) (ts : List Nat) : List Bool := (ts.flatMap (tile g)).flatMap expand
theorem bare_append (g : Nat) (p q : List Nat) :
    bare g (p++q) = bare g p ++ bare g q := by
  simp [bare,List.flatMap_append]
theorem render (g : Nat) (ts : List Nat) (last : Bool) :
    (program g ts last).flatMap expand = bare g ts ++ [last] := by
  cases last <;> simp [program,bare,List.flatMap_append,expand]
theorem clean_factor (n g : Nat) (w p mid s : List Nat) (last : Bool)
    (split : w=p++mid++s) (h : Clean n ((program g w last).flatMap expand)) :
    ∃ bit, Clean n ((program g mid bit).flatMap expand) := by
  rw [render,split,bare_append,bare_append,List.append_assoc,List.append_assoc] at h
  have h' := clean_suffix _ _ _ h
  have hn : bare g s ++ [last] ≠ [] := by simp
  obtain ⟨b,bs,he⟩ := List.exists_cons_of_ne_nil hn
  rw [he,←List.singleton_append] at h'
  refine ⟨b,?_⟩
  rw [render]
  exact clean_prefix _ _ _ (by simpa only [List.append_assoc] using h')

#print axioms clean_factor
end Chart558
