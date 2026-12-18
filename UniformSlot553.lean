import UniformSlotPart0553
import UniformSlotPart1553
import UniformSlotPart2553
import UniformSlotPart3553
import UniformSlotPart4553
namespace UniformSlot553
theorem coordinate (n i : ℕ) (hn : 18≤n) (hi : i≤n) : EqCoord n i := by
  by_cases hl : i≤2
  · interval_cases i <;> first
    | exact case_0 n _ (by omega) hi rfl
    | exact case_1 n _ (by omega) hi rfl
    | exact case_2 n _ (by omega) hi rfl
  by_cases hh : n-i≤12
  · generalize he : n-i = k at hh
    have eq : i=n-k := by omega
    interval_cases k <;> first
    | exact case_3 n i (by omega) hi eq
    | exact case_4 n i (by omega) hi eq
    | exact case_5 n i (by omega) hi eq
    | exact case_6 n i (by omega) hi eq
    | exact case_7 n i (by omega) hi eq
    | exact case_8 n i (by omega) hi eq
    | exact case_9 n i (by omega) hi eq
    | exact case_10 n i (by omega) hi eq
    | exact case_11 n i (by omega) hi eq
    | exact case_12 n i (by omega) hi eq
    | exact case_13 n i (by omega) hi eq
    | exact case_14 n i (by omega) hi eq
    | exact case_15 n i (by omega) hi eq
  exact case_16 n i (by omega) hi (by omega)
#print axioms coordinate
end UniformSlot553
