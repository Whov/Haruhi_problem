import Fast569
namespace Chart558.Repeat569_1
open Fast569
set_option maxRecDepth 100000
set_option maxHeartbeats 50000000
def ts : List (Fin 4) := [0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0]
def word : List Nat := ts.map Fin.val
def rs : List (Nat × Bool) := ts.flatMap (fun t => tile 5 t.val)

def ts0 : List (Fin 4) := []
def head0 : List (Nat × Bool) := ts0.flatMap (fun t => tile 5 t.val)
def pre0 : List (Nat × Bool) := head0 ++ []
def part0 : List (Nat × Bool) := pre0 ++ [(8,false)]
def last0 : Nat × Bool := (53,true)
def post0 : List (Nat × Bool) := [(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(2,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(52,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(52,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(52,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(52,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(2,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(2,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(52,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(52,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(52,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(52,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(2,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true)]
theorem shape0 : rs = pre0 ++ last0 :: post0 := by decide +kernel
theorem length0 : 8 = count pre0 + 8 := by decide +kernel
theorem pref0 : (rs.flatMap expand).take 8 = part0.flatMap expand :=
  take_cert rs pre0 post0 last0 8 8 shape0 (by decide) length0
theorem bit0 : (rs.flatMap expand)[8]? = some false := by
  exact bit_cert rs pre0 post0 last0 8 8 shape0 length0 (by decide)
def init0 (i : Fin 17) : Fin 17 := (#[0, 11, 10, 9, 13, 14, 12, 16, 2, 15, 1, 4, 3, 5, 7, 6, 8] : Array (Fin 17))[index 16 0 0 i.val]!
theorem initOK0 : ∀ i : Fin 17, raw 16 [(8,false)] (index 16 0 0 i.val) = (init0 i).val := by decide +kernel
theorem eval0 (i : Fin 17) : raw 16 part0 (index 16 0 0 i.val) = (fast ts0 (init0 i)).val := by
  simp only [part0,pre0,List.append_assoc]
  change raw 16 (head0 ++ [(8,false)]) _ = _
  rw [raw_append,initOK0]
  exact fast_ok _ _

def ts1 : List (Fin 4) := [0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0]
def head1 : List (Nat × Bool) := ts1.flatMap (fun t => tile 5 t.val)
def pre1 : List (Nat × Bool) := head1 ++ []
def part1 : List (Nat × Bool) := pre1 ++ [(42,false)]
def last1 : Nat × Bool := (53,true)
def post1 : List (Nat × Bool) := [(3,true)]
theorem shape1 : rs = pre1 ++ last1 :: post1 := by decide +kernel
theorem length1 : 19054 = count pre1 + 42 := by decide +kernel
theorem pref1 : (rs.flatMap expand).take 19054 = part1.flatMap expand :=
  take_cert rs pre1 post1 last1 19054 42 shape1 (by decide) length1
theorem bit1 : (rs.flatMap expand)[19054]? = some false := by
  exact bit_cert rs pre1 post1 last1 19054 42 shape1 length1 (by decide)
def init1 (i : Fin 17) : Fin 17 := (#[0, 8, 7, 12, 10, 11, 15, 13, 14, 3, 16, 2, 6, 1, 4, 9, 5] : Array (Fin 17))[index 16 7 8 i.val]!
theorem initOK1 : ∀ i : Fin 17, raw 16 [(42,false)] (index 16 7 8 i.val) = (init1 i).val := by decide +kernel
theorem eval1 (i : Fin 17) : raw 16 part1 (index 16 7 8 i.val) = (fast ts1 (init1 i)).val := by
  simp only [part1,pre1,List.append_assoc]
  change raw 16 (head1 ++ [(42,false)]) _ = _
  rw [raw_append,initOK1]
  exact fast_ok _ _

theorem small_eq : ∀ i : Fin 17, (fast ts0 (init0 i)).val = (fast ts1 (init1 i)).val := by decide +kernel
theorem ord : rowCost 14 part0 + 0 < rowCost 14 part1 + 7 := by decide +kernel
theorem bare_ex : ¬ Clean 16 (rs.flatMap expand) :=
  excluded 16 _ 8 19054 0 7 0 8 false false part0 part1 pref0 pref1 bit0 bit1
      (by decide) (by decide) ord (fun i => (eval0 i).trans ((small_eq i).trans (eval1 i).symm))
theorem local_exclusion (last : Bool) : ¬ Clean 16 ((program 5 word last).flatMap expand) := by
  rw [render]
  apply fun h => bare_ex (clean_prefix _ _ _ h)
#print axioms local_exclusion
end Chart558.Repeat569_1
