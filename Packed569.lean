import Price558
namespace Packed569
open Price558

def code : List Tile → Nat
  | [] => 0
  | x :: xs => x.val * 4^xs.length + code xs

theorem code_lt (xs : List Tile) : code xs < 4^xs.length := by
  induction xs with
  | nil => decide
  | cons x xs ih =>
    have hx := x.isLt
    have h := Nat.mul_le_mul_right (4^xs.length) (show x.val ≤ 3 by omega)
    simp only [code,List.length_cons,Nat.pow_succ] at *
    omega

theorem code_append (xs ys : List Tile) :
    code (xs++ys) = code xs * 4^ys.length + code ys := by
  induction xs with
  | nil => simp [code]
  | cons x xs ih =>
    simp only [List.cons_append,code,ih,List.length_append,Nat.pow_add,Nat.mul_add,
      Nat.add_mul,Nat.mul_assoc,Nat.add_assoc]

theorem code_inj {xs ys : List Tile} (hl : xs.length = ys.length)
    (hc : code xs = code ys) : xs = ys := by
  induction xs generalizing ys with
  | nil => simpa using hl.symm
  | cons x xs ih =>
    cases ys with
    | nil => simp at hl
    | cons y ys =>
      simp only [List.length_cons,Nat.succ.injEq] at hl
      simp only [code,hl] at hc
      have hx := code_lt xs
      have hy := code_lt ys
      rw [hl] at hx
      have hp : 0 < 4^ys.length := by exact Nat.pow_pos (by decide)
      have key (v r : Nat) (hr : r < 4^ys.length) :
          (v*4^ys.length+r)/(4^ys.length) = v := by
        rw [Nat.add_comm,Nat.mul_comm v,Nat.add_mul_div_left _ _ hp,Nat.div_eq_of_lt hr,Nat.zero_add]
      have he := congrArg (fun q => q/(4^ys.length)) hc
      rw [key _ _ hx,key _ _ hy] at he
      have ht : x = y := Fin.ext he
      rw [ht] at hc ⊢
      rw [ih hl (by omega)]

theorem suffix_of_code (xs ys : List Tile) (hl : xs.length ≤ ys.length)
    (hc : code ys % 4^xs.length = code xs) : xs <:+ ys := by
  let k := ys.length-xs.length
  let z := ys.drop k
  have hz : z.length = xs.length := by dsimp [z,k]; rw [List.length_drop]; omega
  have he : ys.take k ++ z = ys := List.take_append_drop _ _
  have hq : code z = code xs := by
    rw [←he,code_append,←hz,Nat.mul_comm (code (ys.take k)),Nat.mul_add_mod,
      Nat.mod_eq_of_lt (code_lt z)] at hc
    exact hc
  refine ⟨ys.take k,?_⟩
  rw [←code_inj hz hq]
  exact he
end Packed569

namespace Packed569
open Price558
structure Node where
  len : Nat
  key : Nat
  pot : Nat
structure Cert where
  a : Nat
  b : Nat
  cap : Nat
  init : Nat
  size : Nat
  nodes : Nat → Node
  edges : Nat → Tile → Nat
  forbidden : List (List Tile)
  block : List (Nat × Nat)
def get (c : Cert) (i : Nat) : Node := c.nodes i
def next (c : Cert) (i : Nat) (z : Tile) : Nat := c.edges i z
def ok (c : Cert) (i : Nat) (z : Tile) : Bool :=
  let j := next c i z
  let s := get c i
  let k := 4*s.key+z.val
  if j < c.size then
    let t := get c j
    decide (t.len ≤ s.len+1 ∧ k % 4^t.len = t.key ∧
      c.a+s.pot ≤ c.b*loss z+t.pot)
  else
    match c.block[j-c.size]? with
    | some (l,v) => decide (l ≤ s.len+1 ∧ k % 4^l = v)
    | none => false
def capAt (c : Cert) (i : Nat) : Prop := (get c i).pot ≤ c.cap+c.init
theorem cut (ys : List Tile) (k : Nat) (h : k ≤ ys.length) :
    ∃ t : List Tile, t <:+ ys ∧ t.length = k ∧ code t = code ys % 4^k := by
  let a := ys.length-k
  let t := ys.drop a
  have ht : t.length = k := by dsimp [t,a];rw [List.length_drop];omega
  have he : ys.take a ++ t = ys := List.take_append_drop _ _
  refine ⟨t,⟨ys.take a,he⟩,ht,?_⟩
  rw [←he,code_append,←ht,Nat.mul_comm (code (ys.take a)),Nat.mul_add_mod,
    Nat.mod_eq_of_lt (code_lt t)]

theorem sound (c : Cert) (hn : 0 < c.size)
    (hzero : (get c 0).len = 0 ∧ (get c 0).key = 0 ∧ (get c 0).pot = c.init)
    (hblock : c.block = (c.forbidden.map fun w => (w.length,code w)))
    (hh : ∀ i < c.size, ∀ z, ok c i z = true)
    (hcap : ∀ i < c.size, capAt c i)
    (xs : List Tile) (hs : ∀ w ∈ c.forbidden, ¬ w <:+: xs) :
    c.a*xs.length ≤ c.b*losses xs+c.cap := by
  have step (xs : List Tile) (safe : ∀ w ∈ c.forbidden, ¬ w <:+: xs) :
      ∃ i, i < c.size ∧ ∃ t : List Tile, t <:+ xs ∧
      t.length = (get c i).len ∧ code t = (get c i).key ∧
      c.a*xs.length+c.init ≤ c.b*losses xs+(get c i).pot := by
    induction xs using List.reverseRecOn with
    | nil => exact ⟨0,hn,[],by simp,hzero.1.symm,hzero.2.1.symm,by simp [hzero,losses]⟩
    | append_singleton pre z ih =>
      have hp : ∀ w ∈ c.forbidden, ¬ w <:+: pre := fun w hw hi =>
        safe w hw (hi.trans (List.prefix_append pre [z]).isInfix)
      obtain ⟨i,hi,t,ht,hl,hk,ine⟩ := ih hp
      have ep : t++[z] <:+ pre++[z] := by
        obtain ⟨p,he⟩ := ht
        exact ⟨p,by simp [←he,List.append_assoc]⟩
      have hlen : (t++[z]).length = (get c i).len+1 := by simp [hl]
      have hkey : code (t++[z]) = 4*(get c i).key+z.val := by
        rw [code_append,hk]
        simp [code,Nat.mul_comm]
      let j := next c i z
      have H := hh i hi z
      by_cases hj : j < c.size
      · have h : (get c j).len ≤ (get c i).len+1 ∧
            (4*(get c i).key+z.val) % 4^(get c j).len = (get c j).key ∧
            c.a+(get c i).pot ≤ c.b*loss z+(get c j).pot := by simpa [ok,j,hj] using H
        obtain ⟨u,hu,hul,huk⟩ := cut (t++[z]) (get c j).len (by rw [hlen]; exact h.1)
        refine ⟨j,hj,u,hu.trans ep,hul,by rwa [hkey,h.2.1] at huk,?_⟩
        have hz : losses (pre++[z]) = losses pre+loss z := by simp [losses,List.sum_append]
        simp only [List.length_append,List.length_singleton,hz,Nat.mul_add,Nat.mul_one]
        omega
      · have hh' : (match c.block[j-c.size]? with
            | some (l,v) => decide (l ≤ (get c i).len+1 ∧ (4*(get c i).key+z.val) % 4^l = v)
            | none => false) = true := by simpa only [ok,j,if_neg hj] using H
        rw [hblock,List.getElem?_map] at hh'
        cases he : c.forbidden[j-c.size]? with
        | none => simp [he] at hh'
        | some w =>
          have hw : w ∈ c.forbidden := List.mem_of_getElem? he
          have hh'' : w.length ≤ (t++[z]).length ∧
              code (t++[z]) % 4^w.length = code w := by
            rw [hlen,hkey]
            simpa [he] using hh'
          exact False.elim (safe w hw ((suffix_of_code _ _ hh''.1 hh''.2).trans ep).isInfix)
  obtain ⟨i,hi,_,_,_,_,h⟩ := step xs hs
  have hcap' : (get c i).pot ≤ c.cap+c.init := hcap i hi
  omega
#print axioms sound
end Packed569
