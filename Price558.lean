import Mathlib.Data.List.Induction
namespace Price558
abbrev Tile := Fin 4
def loss (z : Tile) : Nat := if z.val=0 then 0 else if z.val=3 then 2 else 1
def losses (xs : List Tile) := (xs.map loss).sum
structure Cert where
  a : Nat
  b : Nat
  cap : Nat
  init : Nat
  label : Array (List Tile)
  pot : Array Nat
  table : Array (Array Nat)
  forbidden : List (List Tile)
abbrev state (c : Cert) := Fin c.label.size
def ok (c : Cert) (s : state c) (z : Tile) : Bool :=
  let i := c.table[s.val]![z.val]!
  if i < c.label.size then
    c.label[i]!.isSuffixOf (c.label[s.val]! ++ [z]) &&
      decide (c.a+c.pot[s.val]! ≤ c.b*loss z+c.pot[i]!)
  else c.forbidden.any (fun w => w.isSuffixOf (c.label[s.val]! ++ [z]))
def allowed (c : Cert) (xs : List Tile) := ∀ w ∈ c.forbidden, ¬ w <:+: xs
theorem sound (c : Cert) (hn : 0 < c.label.size)
    (hr : c.label[0]! = []) (hi : c.pot[0]! = c.init)
    (hcap : ∀ s : state c, c.pot[s.val]! ≤ c.cap+c.init)
    (hh : ∀ (s : state c) (z : Tile), ok c s z = true)
    (xs : List Tile) (hs : allowed c xs) :
    c.a*xs.length ≤ c.b*losses xs+c.cap := by
  have step (xs : List Tile) (safe : allowed c xs) :
      ∃ s : state c, c.label[s.val]! <:+ xs ∧
        c.a*xs.length+c.init ≤ c.b*losses xs+c.pot[s.val]! := by
    induction xs using List.reverseRecOn with
    | nil =>
      refine ⟨⟨0,hn⟩,?_,?_⟩
      · simpa [hr]
      · simp [hi,losses]
    | append_singleton pre z ih =>
      have hp : allowed c pre := fun w hw hw' =>
        safe w hw (hw'.trans (List.prefix_append pre [z]).isInfix)
      obtain ⟨s,ht,ine⟩ := ih hp
      have ep : c.label[s.val]! ++ [z] <:+ pre ++ [z] := by
        obtain ⟨p,he⟩ := ht
        exact ⟨p,by simp [←he,List.append_assoc]⟩
      let v := c.table[s.val]![z.val]!
      have H := hh s z
      by_cases hv : v < c.label.size
      · have h : (c.label[v]!.isSuffixOf (c.label[s.val]! ++ [z]) = true) ∧
            c.a+c.pot[s.val]! ≤ c.b*loss z+c.pot[v]! := by simpa [ok,v,show c.table[s.val]![z.val]! < c.label.size from hv] using H
        refine ⟨⟨v,hv⟩,(List.isSuffixOf_iff_suffix.mp h.1).trans ep,?_⟩
        have hl : losses (pre++[z]) = losses pre+loss z := by simp [losses,List.sum_append]
        simp only [List.length_append,List.length_singleton,hl,Nat.mul_add,Nat.mul_one] at *
        omega
      · have h : c.forbidden.any (fun w => w.isSuffixOf (c.label[s.val]! ++ [z])) = true := by
          simpa [ok,v,show ¬ c.table[s.val]![z.val]! < c.label.size from hv] using H
        obtain ⟨w,hw,he⟩ := List.any_eq_true.mp h
        exact False.elim (safe w hw ((List.isSuffixOf_iff_suffix.mp he).trans ep).isInfix)
  obtain ⟨s,_,h⟩ := step xs hs
  have := hcap s
  omega
#print axioms sound
end Price558
