import PMachC

/-! The gap search with a memory, as one loop. Computed part.
A state is a last vertex `x`, a sum `z > 0`, the last eight rows `h` (six bits each) and the number of rows `d`.
A finished state is stored with the largest sum for which its search would have been the same, and with the number
of last rows whose blocks mattered; later states that agree with it are skipped. -/
namespace Priced

@[inline] def mn (a b : UInt64) : UInt64 := if a ≤ b then a else b
@[inline] def place (x h : UInt64) : UInt64 :=
  (32:UInt64)*x + (2:UInt64)*((((h &&& (2047:UInt64)) * (2654435769:UInt64)) >>> (7:UInt64)) &&& (15:UInt64))
@[inline] def wordM (w : UInt64) : UInt64 := w / 281474976710656 % 8 + 1
@[inline] def wordZ (w : UInt64) : UInt64 := w / 2251799813685248
@[inline] def covers (w z h d : UInt64) : Bool :=
  let r : UInt64 := (w ^^^ h) <<< ((67:UInt64) - (6:UInt64)*wordM w)
  z ≤ wordZ w && r == 0 && wordM w ≤ d
@[inline] def mkWord (z m h : UInt64) : UInt64 := h + 281474976710656*((m-1) + 8*z)
@[inline] def tagOf (h : UInt64) : UInt64 := 35*(h/64%8) + 7*(h/8%8) + h%8
@[inline] def push (h j e : UInt64) : UInt64 := 64*(h % 4398046511104) + 8*j + e
@[inline] def nxtQ (S : Quick) (x j : UInt64) : UInt64 :=
  if j < 3 then (at64 S.nxt (2*x.toNat) >>> ((16:UInt64)*j)) &&& (65535:UInt64)
  else (at64 S.nxt (2*x.toNat+1) >>> ((16:UInt64)*(j-3))) &&& (65535:UInt64)
@[inline] def frA (h j e : UInt64) : Nat := (h + 281474976710656*(j + 8*e)).toNat
@[inline] def frB (x v z sl low : UInt64) : Nat := (x + 65536*(v + 8192*(z + 4096*(sl + 4096*low)))).toNat
@[inline] def bX (b : UInt64) : UInt64 := b % 65536
@[inline] def bV (b : UInt64) : UInt64 := b / 65536 % 8192
@[inline] def bZ (b : UInt64) : UInt64 := b / 536870912 % 4096
@[inline] def bS (b : UInt64) : UInt64 := b / 2199023255552 % 4096
@[inline] def bL (b : UInt64) : UInt64 := b / 9007199254740992
@[inline] def aH (a : UInt64) : UInt64 := a % 281474976710656
@[inline] def aJ (a : UInt64) : UInt64 := a / 281474976710656 % 8
@[inline] def aE (a : UInt64) : UInt64 := a / 2251799813685248
@[inline] def store (tb : Array Nat) (i w : UInt64) : Array Nat :=
  if at64 tb i.toNat >>> (51:UInt64) ≤ at64 tb (i.toNat+1) >>> (51:UInt64)
  then tb.setIfInBounds i.toNat w.toNat else tb.setIfInBounds (i.toNat+1) w.toNat

/-- Put the first `k` blocks of the word `w` back; `r` blocks of the row are left, the last three are in `b`. -/
def backB (s₀ : ByteArray) (b : UInt64) : Nat → Nat → UInt64 → ByteArray → ByteArray
  | 0,_,_,s => s
  | k+1,r,w,s => let c := (w &&& 8191).toNat
    backB s₀ b k (r-1) (if r == 4 then b else w >>> 13) (put s c (look s₀ c))
@[inline] def backQ (S : Quick) (s₀ : ByteArray) (y e : UInt64) (s : ByteArray) : ByteArray :=
  backB s₀ (at64 S.recs (4*y.toNat+1)) e.toNat 7 (at64 S.recs (4*y.toNat)) s

/-- `e = 8`: look at row `j` after the state. Otherwise row `y` with `e` blocks taken and the sum `v`. -/
def flat (S : Quick) (need s₀ : ByteArray) (base kap top : UInt64) :
    Nat → Array Nat → Array Nat → ByteArray → ByteArray →
    UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → ByteArray
  | 0,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_ => ByteArray.empty
  | n+1,st,tb,dp,s,x,z,h,d,j,sl,low,y,e,v,w =>
    if e == 8 then
      if j < 5 then
        let y := nxtQ S x j
        let r := byte need (8*y.toNat+7)
        if z / 16 < r then
          flat S need s₀ base kap top n st tb dp s x z h d (j+1) (mn sl (16*r-1-z)) low y 8 v w
        else
          let r := byte need (8*y.toNat + ((at64 S.cap (tagOf h).toNat >>> ((3:UInt64)*j)) &&& (7:UInt64)).toNat)
          if z / 16 < r then
            flat S need s₀ base kap top n st tb dp s x z h d (j+1) (mn sl (16*r-1-z)) (if d ≤ 2 then 0 else mn low (d-2)) y 8 v w
          else flat S need s₀ base kap top n st tb dp s x z h d j sl low y 0 z (at64 S.recs (4*y.toNat))
      else
        let m := if low < d then d - low else 1
        let tb := if m ≤ 8 then store tb (place x h) (mkWord (z+sl) m h) else tb
        let a := at64 st (st.size-1)
        let b := at64 st (st.size-2)
        let e := aE a + 1
        let j := aJ a
        let x := bX b
        let y := if d == 1 then x else nxtQ S x j
        flat S need s₀ base kap top n st.pop.pop tb dp s x (bZ b) (aH a) (d-1) j (mn sl (bS b)) (mn low (bL b))
          y e (bV b) (wordQ S y e)
    else
      let c := w &&& (8191:UInt64)
      let t := if e == 7 then 0 else look64 s c
      if t == 0 then
        let s := backQ S s₀ y e s
        if d == 0 then
          if y == 0 then s else
          flat S need s₀ base kap top n st tb dp s (y-1) 0 7 0 0 0 0 (y-1) 0 0 (at64 S.recs (4*(y-1).toNat))
        else
          flat S need s₀ base kap top n st tb dp s x z h d (j+1) sl (if e == 7 then low else mn low (look64 dp c)) y 8 v w
      else
        let v := v + base + 4*t
        let s := put s c.toNat 0
        let dp := put dp c.toNat d.toUInt8
        let w' := if e == 3 then at64 S.recs (4*y.toNat+1) else w >>> (13:UInt64)
        if v ≤ kap then
          flat S need s₀ base kap top n st tb dp s x z h d j (mn sl (kap-v)) low y (e+1) v w'
        else if top < v then ByteArray.empty else
          let x' := lastQ S y e
          let z' := v - kap
          let h' := push h j e
          let i := place x' h'
          let a := at64 tb i.toNat
          if covers a z' h' (d+1) then
            flat S need s₀ base kap top n st tb dp s x z h d j (mn sl (wordZ a - z')) (mn low (d+1 - wordM a)) y (e+1) v w'
          else
            let b := at64 tb (i.toNat+1)
            if covers b z' h' (d+1) then
              flat S need s₀ base kap top n st tb dp s x z h d j (mn sl (wordZ b - z')) (mn low (d+1 - wordM b)) y (e+1) v w'
            else if 250 ≤ d then ByteArray.empty else
              flat S need s₀ base kap top n ((st.push (frB x v z sl low)).push (frA h j e)) tb dp s
                x' z' h' (d+1) 0 (top-v) (d+1) y 8 v w

def gapF (F : Net) (S : Quick) (base kap top : Nat) (rows : Nat) (s : ByteArray) : ByteArray :=
  let y := (rows-1).toUInt64
  flat S (needOf F base kap rows s) s base.toUInt64 kap.toUInt64 top.toUInt64 1000000000000 #[]
    (Array.replicate (32*rows) 0) (tabulate (fun _ => 255) 5040 ByteArray.empty) s y 0 7 0 0 0 0 y 0 0 (at64 S.recs (4*y.toNat))

/-- The blocks of a row are different, and a row is determined by its last vertex, a vertex by the next row. -/
def flatOK (F : Net) (n : Nat) : Bool :=
  let A := (List.range (7*n)).foldl (fun a i => a.setIfInBounds (7*at' F.lst i + i%7) (i/7)) (Array.replicate (7*n) 0)
  let B := (List.range (5*n)).foldl (fun a i => a.setIfInBounds (5*at' F.suc i + i%5) (i/5)) (Array.replicate (5*n) 0)
  (List.range n).all fun y =>
    ((List.range 7).all fun e => at' A (7*at' F.lst (7*y+e)+e) == y &&
      (List.range e).all fun i => at' F.blk (7*y+i) != at' F.blk (7*y+e)) &&
    (List.range 5).all fun j => at' B (5*at' F.suc (5*y+j)+j) == y
end Priced
