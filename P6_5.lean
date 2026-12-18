import Prefix558
import W6_5
namespace Chart558.P6_5
open Chart558.W6_5
set_option maxRecDepth 30000
set_option maxHeartbeats 30000000
def word : List Nat := [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]
def prea0 : List (Nat × Bool) := []
def posta0 : List (Nat × Bool) := [(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(75,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(75,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(75,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(75,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(75,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(75,true),(4,true),(1,false)]
def runa0 : Nat × Bool := (75,true)
theorem shapea0 : program 6 word false = prea0 ++ runa0 :: posta0 := by
  decide +kernel
theorem prefixa0 :
    ((program 6 word false).flatMap expand).take 1 = a.flatMap expand := by
  have H := take_cert _ _ _ _ 1 1 shapea0 (by decide) (by decide +kernel)
  have eq : prea0 ++ [(1,false)] = a ++ [ (0,false)] ∨
      prea0 ++ [(1,false)] = a := by decide +kernel
  rcases eq with e|e
  · rw [H,e]; simp [expand]
  · rwa [e] at H
theorem bita0 :
    ((program 6 word false).flatMap expand)[1]? = some false := by
  exact bit_cert _ _ _ _ 1 1 shapea0 (by decide +kernel) (by decide)
def prea1 : List (Nat × Bool) := []
def posta1 : List (Nat × Bool) := [(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(75,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(75,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(75,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(75,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(75,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(75,true),(4,true),(0,true)]
def runa1 : Nat × Bool := (75,true)
theorem shapea1 : program 6 word true = prea1 ++ runa1 :: posta1 := by
  decide +kernel
theorem prefixa1 :
    ((program 6 word true).flatMap expand).take 1 = a.flatMap expand := by
  have H := take_cert _ _ _ _ 1 1 shapea1 (by decide) (by decide +kernel)
  have eq : prea1 ++ [(1,false)] = a ++ [ (0,false)] ∨
      prea1 ++ [(1,false)] = a := by decide +kernel
  rcases eq with e|e
  · rw [H,e]; simp [expand]
  · rwa [e] at H
theorem bita1 :
    ((program 6 word true).flatMap expand)[1]? = some false := by
  exact bit_cert _ _ _ _ 1 1 shapea1 (by decide +kernel) (by decide)
def preb0 : List (Nat × Bool) := [(75,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(75,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(75,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(75,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(75,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(75,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true)]
def postb0 : List (Nat × Bool) := [(4,true),(1,false)]
def runb0 : Nat × Bool := (75,true)
theorem shapeb0 : program 6 word false = preb0 ++ runb0 :: postb0 := by
  decide +kernel
theorem prefixb0 :
    ((program 6 word false).flatMap expand).take 8887 = b.flatMap expand := by
  have H := take_cert _ _ _ _ 8887 37 shapeb0 (by decide) (by decide +kernel)
  have eq : preb0 ++ [(37,false)] = b ++ [ (0,false)] ∨
      preb0 ++ [(37,false)] = b := by decide +kernel
  rcases eq with e|e
  · rw [H,e]; simp [expand]
  · rwa [e] at H
theorem bitb0 :
    ((program 6 word false).flatMap expand)[8887]? = some false := by
  exact bit_cert _ _ _ _ 8887 37 shapeb0 (by decide +kernel) (by decide)
def preb1 : List (Nat × Bool) := [(75,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(75,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(75,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(75,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(75,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(75,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true)]
def postb1 : List (Nat × Bool) := [(4,true),(0,true)]
def runb1 : Nat × Bool := (75,true)
theorem shapeb1 : program 6 word true = preb1 ++ runb1 :: postb1 := by
  decide +kernel
theorem prefixb1 :
    ((program 6 word true).flatMap expand).take 8887 = b.flatMap expand := by
  have H := take_cert _ _ _ _ 8887 37 shapeb1 (by decide) (by decide +kernel)
  have eq : preb1 ++ [(37,false)] = b ++ [ (0,false)] ∨
      preb1 ++ [(37,false)] = b := by decide +kernel
  rcases eq with e|e
  · rw [H,e]; simp [expand]
  · rwa [e] at H
theorem bitb1 :
    ((program 6 word true).flatMap expand)[8887]? = some false := by
  exact bit_cert _ _ _ _ 8887 37 shapeb1 (by decide +kernel) (by decide)
end Chart558.P6_5
