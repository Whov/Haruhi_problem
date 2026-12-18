import Clean558
namespace Chart558.Fast569
theorem raw_append (p q : List (Nat × Bool)) (i : Nat) :
    raw 16 (p ++ q) i = raw 16 p (raw 16 q i) := by simp [raw,List.foldr_append]
def data : Array (Array (Fin 17)) := #[#[0, 9, 6, 7, 8, 10, 12, 11, 13, 15, 14, 16, 3, 2, 1, 5, 4],#[0, 12, 9, 10, 11, 13, 15, 14, 16, 3, 2, 1, 6, 4, 5, 8, 7],#[0, 12, 9, 10, 11, 13, 15, 14, 16, 3, 2, 1, 5, 4, 6, 7, 8],#[0, 9, 6, 7, 8, 10, 12, 11, 13, 15, 14, 16, 3, 2, 1, 5, 4]]
def tab (t : Fin 4) (i : Fin 17) : Fin 17 := data[t.val]![i.val]!
theorem tab_ok : ∀ (t : Fin 4) (i : Fin 17), (tab t i).val = raw 16 (tile 5 t.val) i.val := by decide +kernel
def fast (ts : List (Fin 4)) (i : Fin 17) : Fin 17 := ts.foldr tab i
theorem fast_ok (ts : List (Fin 4)) (i : Fin 17) :
    raw 16 (ts.flatMap (fun t => tile 5 t.val)) i.val = (fast ts i).val := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    rw [List.flatMap_cons,raw_append,ih]
    exact (tab_ok t (fast ts i)).symm
end Chart558.Fast569
