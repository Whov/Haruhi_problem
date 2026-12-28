import LazyEval

/-!
# The search of `LazyEval.lean` for 11 symbols, on 64-bit words

`extL` does the same as `ext`, without leaving anything for later. It returns the table it was given when all is
covered, and the empty array otherwise. `LazyFastSound.lean` proves that `run p C cut = true` implies the lower bound.
-/

namespace LazyEval

open GapEval (P)
/-- `stepPiece 11 2 4`, `stepPiece 11 1 4`, `stepPiece 11 0 4` on 64-bit words. -/
@[inline] def fin11 (y last : UInt64) : UInt64 :=
  ((y &&& 0xffffffff) <<< 12) + (((y >>> 32) &&& 15) <<< 8) + ((y >>> 36) <<< 4) + last
@[inline] def step2 (c : UInt64) : UInt64 :=
  let u := c >>> 4
  fin11 (((u &&& 0xfff) <<< 28) + (u >>> 12)) (c &&& 15)
@[inline] def step1 (c : UInt64) : UInt64 :=
  let u := c >>> 4
  fin11 (((u &&& 0xff) <<< 32) + (u >>> 8)) (c &&& 15)
@[inline] def step0 (c : UInt64) : UInt64 :=
  let u := c >>> 4
  fin11 (((u &&& 0xf) <<< 36) + (u >>> 4)) (c &&& 15)

/-- Four times the place of the digit `1`. -/
def place1U : Nat → UInt64 → UInt64 → UInt64
  | 0, _, p => p
  | n + 1, c, p => if c &&& 15 == 1 then p else place1U n (c >>> 4) (p + 4)

/-- `key 11` on 64-bit words. -/
@[inline] def keyU (x : UInt64) : UInt64 :=
  let u := x >>> 4
  let p := place1U 9 u 0
  ((((u &&& (((1 : UInt64) <<< (p + 4)) - 1)) <<< (36 - p)) + (u >>> (p + 4))) <<< 4) + (x &&& 15)

/-- The place of a key in the table. -/
@[inline] def hashU (ky : UInt64) : Nat :=
  let h := ky * (0x9E3779B1 : UInt64)
  ((h ^^^ (h >>> 32)) &&& (0x7fff : UInt64)).toNat

/-- The search, as `ext`. -/
def extL (p : P) (A : Array (List Ctx)) (Gu : Int) : Nat → List Nat → Nat → Nat → UInt64 → Int → Array Nat → Array Nat
  | 0, _, _, _, _, _, _ => #[]
  | f + 1, gs, z, i, x, a, T =>
    let ky := (keyU x).toNat
    let s := find T ky (probes p.k) (hashU (keyU x))
    if s == 0 then (if a + (p.cn : Int) * (z : Int) ≤ Gu then T else #[])
    else
      let T := T.setIfInBounds (s - 1) ky
      let x' := if i == 0 then step2 x else if i == 8 then step1 x else step0 x
      let e := closeE 11 i
      if e == 4 && i != 0 then
        let T := if i + 1 == 8 then extL p A Gu f gs (z + 1) 0 x' a T else extL p A Gu f gs z (i + 1) x' a T
        if T.size == 0 then T else T.setIfInBounds (s - 1) 0
      else
        let T :=
          if e == 4 then T
          else
            let b := a + gain p z e
            let gs' := (4 * z + e) :: gs
            if covered Gu gs' b A then T else extL p A Gu f gs' 0 0 x' b T
        if T.size == 0 then T
        else
          let T := if i == 0 then
              if covered Gu ((4 * z + 3) :: gs) (a + gain p z 3) A then T else extL p A Gu f gs z 8 x' a T
            else T
          if T.size == 0 then T
          else
            let T := if i == 15 then T else extL p A Gu f gs z (i + 1) x' a T
            if T.size == 0 then T else T.setIfInBounds (s - 1) 0

/-- The search of a continuation left for later. -/
def laterL (p : P) (A : Array (List Ctx)) (j : Job) : Bool :=
  let (x, T) := load p.k j.gs
  (extL p A j.Gu (fuel p.k) j.gs 0 0 x.toUInt64 j.a T).size != 0

/-! Each task works on its own copy of the numbers, the contexts and its job. Otherwise all tasks would keep
changing the reference counts of the same few objects, which makes the search several times slower. The copies are
made by adding `d`, which is always `0`. -/

@[noinline] def copyP (d : Nat) (p : P) : P := ⟨p.k + d, p.cn + d, p.bn + d, p.q + d⟩
@[noinline] def copyL (d : Nat) (l : List Nat) : List Nat := l.map (· + d)
@[noinline] def copyCtx (d : Nat) (c : Ctx) : Ctx := ⟨c.G + (d : Int), copyL d c.w⟩
@[noinline] def copyJob (d : Nat) (j : Job) : Job := ⟨copyL d j.gs, j.a + (d : Int), j.Gu + (d : Int)⟩

@[noinline] def laterC (p : P) (C : List Ctx) (d : Nat) (j : Job) : Bool :=
  laterL (copyP d p) (index (C.map (copyCtx d))) (copyJob d j)

/-- All continuations of all contexts are covered. -/
def searchL (p : P) (C : List Ctx) (cut : Nat) : Bool :=
  let A := index C
  let rs := C.map (first p A cut)
  rs.all (·.1) && allPar (laterC p C 0) (rs.flatMap (·.2))

def runL (p : P) (C : List Ctx) (cut : Nat) : Bool :=
  pairsOk p (buildPot p) && rootOk p C && searchL p C cut

end LazyEval
