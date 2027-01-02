import PFastC

/-! The gap search as one loop with an explicit stack. Computed part.
A stack entry is a row `y` of which `e` blocks are taken, with the sum `v` so far, and a tag that says how the
row was reached: `35*(blocks of the row before - 1) + 7*(kind of step)`, or 245 for a first row. -/
namespace Priced

/-- Four numbers per row: blocks 0-3; blocks 4-6 and last vertex 0; last vertices 1-3; last vertices 4-6.
`nxt`: two numbers per vertex, the five following rows. `cap`: per pair of steps, how many blocks of each
following row can be free, 3 bits each. -/
structure Quick where
  recs : Array Nat
  nxt : Array Nat
  cap : Array Nat

@[inline] def blockQ (S : Quick) (y e : UInt64) : UInt64 :=
  if e < 4 then (at64 S.recs (4*y.toNat) >>> (13*e)) &&& 8191 else (at64 S.recs (4*y.toNat+1) >>> (13*(e-4))) &&& 8191
@[inline] def wordQ (S : Quick) (y e : UInt64) : UInt64 :=
  if e < 4 then at64 S.recs (4*y.toNat) >>> (13*e) else at64 S.recs (4*y.toNat+1) >>> (13*(e-4))
@[inline] def lastQ (S : Quick) (y e : UInt64) : UInt64 :=
  if e == 0 then at64 S.recs (4*y.toNat+1) >>> 39
  else if e < 4 then (at64 S.recs (4*y.toNat+2) >>> (16*(e-1))) &&& 65535
  else (at64 S.recs (4*y.toNat+3) >>> (16*(e-4))) &&& 65535
@[inline] def capQ (S : Quick) (t j : UInt64) : UInt64 := (at64 S.cap t.toNat >>> (3*j)) &&& 7

@[inline] def item (y e v tag : UInt64) : Nat := (y + 65536*(e + 8*(tag + 512*v))).toNat
@[inline] def itemY (u : UInt64) : UInt64 := u % 65536
@[inline] def itemE (u : UInt64) : UInt64 := u / 65536 % 8
@[inline] def itemT (u : UInt64) : UInt64 := u / 524288 % 512
@[inline] def itemV (u : UInt64) : UInt64 := u / 268435456

/-- Put the first `k` blocks of row `y` back. -/
def back (S : Quick) (s₀ : ByteArray) (y : UInt64) : Nat → ByteArray → ByteArray
  | 0,s => s
  | k+1,s => let c := (blockQ S y k.toUInt64).toNat; back S s₀ y k (put s c (look s₀ c))

@[inline] def byte (s : ByteArray) (p : Nat) : UInt64 := if h : p < s.size then s[p].toUInt64 else 0

/-- Push row `y` unless the table says that none of its first `c` blocks can end with a positive sum. -/
@[inline] def addRow (need : ByteArray) (z y c tag : UInt64) (st : Array Nat) : Array Nat :=
  if z / 16 < byte need (8*y+c).toNat then st else st.push (item y 0 z tag)

@[inline] def addRows (S : Quick) (need : ByteArray) (x t z : UInt64) (st : Array Nat) : Array Nat :=
  let ca := at64 S.cap t.toNat
  let p := at64 S.nxt (2*x.toNat)
  let q := at64 S.nxt (2*x.toNat+1)
  let tg := 35 * (t % 7)
  addRow need z (q >>> 16) ((ca >>> 12) &&& 7) (tg+28) <|
  addRow need z (q &&& 65535) ((ca >>> 9) &&& 7) (tg+21) <|
  addRow need z (p >>> 32) ((ca >>> 6) &&& 7) (tg+14) <|
  addRow need z ((p >>> 16) &&& 65535) ((ca >>> 3) &&& 7) (tg+7) <|
  addRow need z (p &&& 65535) (ca &&& 7) tg st

def mach (S : Quick) (need s₀ : ByteArray) (base kap top : UInt64) :
    Nat → Array Nat → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → ByteArray → ByteArray
  | 0,_,_,_,_,_,_,_ => ByteArray.empty
  | n+1,st,y,e,v,tag,w,s =>
    let c := w &&& 8191
    let t := if e == 7 then 0 else look64 s c
    if t == 0 then
      let s := back S s₀ y e.toNat s
      if st.size == 0 then s else
      let u := at64 st (st.size-1)
      mach S need s₀ base kap top n st.pop (itemY u) (itemE u) (itemV u) (itemT u) (wordQ S (itemY u) (itemE u)) s
    else
      let v := v + base + 4*t
      let s := put s c.toNat 0
      if v ≤ kap then
        mach S need s₀ base kap top n st y (e+1) v tag (if e == 3 then at64 S.recs (4*y.toNat+1) else w >>> 13) s
      else if top < v then ByteArray.empty else
        let st := addRows S need (lastQ S y e) (tag+e) (v-kap) (st.push (item y (e+1) v tag))
        if st.size == 0 then s else
        let u := at64 st (st.size-1)
        mach S need s₀ base kap top n st.pop (itemY u) (itemE u) (itemV u) (itemT u) (wordQ S (itemY u) (itemE u)) s

/-- `z` has to be at least 16 times this number for one of the first blocks to end with a sum above `kap`. -/
def low (F : Net) (base kap : Nat) (s : ByteArray) : Nat → Nat → Nat → Nat
  | 0,_,_ => 255
  | k+1,p,v =>
    let t := look s (at' F.blk p)
    if t == 0 then 255 else
    let v := v + base + 4*t.toNat
    if kap ≤ v then 0 else min ((kap-v)/16) (low F base kap s k (p+1) v)

def tabulate (f : Nat → UInt8) : Nat → ByteArray → ByteArray
  | 0,o => o
  | n+1,o => tabulate f n (o.push (f o.size))

def needOf (F : Net) (base kap rows : Nat) (s : ByteArray) : ByteArray :=
  tabulate (fun i => (low F base kap s (i%8) (7*(i/8)) 0).toUInt8) (8*rows) (ByteArray.emptyWithCapacity (8*rows))

/-- All first rows. -/
def firsts : Nat → Array Nat → Array Nat
  | 0,st => st
  | y+1,st => firsts y (st.push (item y.toUInt64 0 0 245))

def gapM (F : Net) (S : Quick) (base kap top : Nat) (rows : Nat) (s : ByteArray) : ByteArray :=
  let st := firsts rows #[]
  let u := at64 st (st.size-1)
  mach S (needOf F base kap rows s) s base.toUInt64 kap.toUInt64 top.toUInt64 1000000000000 st.pop
    (itemY u) (itemE u) (itemV u) (itemT u) (wordQ S (itemY u) (itemE u)) s

def quickOf (F : Net) (n : Nat) : Quick where
  recs := (Array.range (4*n)).map fun i =>
    let y := i/4
    let g := fun j => at' F.blk (7*y+j)
    let l := fun j => at' F.lst (7*y+j)
    match i%4 with
    | 0 => g 0 + 8192*(g 1 + 8192*(g 2 + 8192*g 3))
    | 1 => g 4 + 8192*(g 5 + 8192*(g 6 + 8192*l 0))
    | 2 => l 1 + 65536*(l 2 + 65536*l 3)
    | _ => l 4 + 65536*(l 5 + 65536*l 6)
  nxt := (Array.range (2*n)).map fun i =>
    let u := fun j => at' F.suc (5*(i/2)+j)
    if i%2 == 0 then u 0 + 65536*(u 1 + 65536*u 2) else u 3 + 65536*u 4
  cap := (Array.range 252).map fun t =>
    -- from row 0: e0+1 blocks, step j, e+1 blocks; from 245 on only the second row
    let e0 := t/35; let j := t%35/7; let e := t%7
    let B1 := if t < 245 then (List.range (e0+1)).map fun k => at' F.blk k else []
    let y := if t < 245 then at' F.suc (5 * at' F.lst e0 + j) else 0
    let B2 := (List.range (e+1)).map fun k => at' F.blk (7*y+k)
    let x := at' F.lst (7*y+e)
    (List.range 5).foldl (fun a j => let y := at' F.suc (5*x+j)
      a + 8^j * ((List.range 7).takeWhile fun k => !(B1 ++ B2).contains (at' F.blk (7*y+k))).length) 0

/-- Rows after a row with first blocks `U` used: the block at place `cap` is used. -/
def capAfter (F : Net) (S : Quick) (U : List Nat) (t x : Nat) : Bool :=
  (List.range 5).all fun j =>
    let c := (capQ S t.toUInt64 j.toUInt64).toNat
    c == 7 || U.contains (at' F.blk (7 * at' F.suc (5*x+j) + c))

def capOK (F : Net) (S : Quick) (y : Nat) : Bool :=
  (List.range 7).all fun e₀ =>
    let U := (List.range (e₀+1)).map fun i => at' F.blk (7*y+i)
    capAfter F S U (245+e₀) (at' F.lst (7*y+e₀)) &&
    (List.range 5).all fun j =>
      let y' := at' F.suc (5 * at' F.lst (7*y+e₀) + j)
      (List.range 7).all fun e =>
        capAfter F S ((List.range (e+1)).map (fun i => at' F.blk (7*y'+i)) ++ U) (35*e₀+7*j+e) (at' F.lst (7*y'+e))

def rowOK (F : Net) (S : Quick) (n y : Nat) : Bool :=
  (List.range 7).all (fun e =>
    (blockQ S y.toUInt64 e.toUInt64).toNat == at' F.blk (7*y+e) &&
    (lastQ S y.toUInt64 e.toUInt64).toNat == at' F.lst (7*y+e) && decide (at' F.lst (7*y+e) < n)) &&
  (List.range 8).all (fun e =>
    blocks64 (at64 S.recs (4*y+1)) (7-e) (wordQ S y.toUInt64 e.toUInt64) == (List.range (7-e)).map fun j => at' F.blk (7*y+e+j)) &&
  (let p := at64 S.nxt (2*y)
   let q := at64 S.nxt (2*y+1)
   (p &&& 65535).toNat == at' F.suc (5*y) && ((p >>> 16) &&& 65535).toNat == at' F.suc (5*y+1) &&
   (p >>> 32).toNat == at' F.suc (5*y+2) && (q &&& 65535).toNat == at' F.suc (5*y+3) &&
   (q >>> 16).toNat == at' F.suc (5*y+4))

def quickOK (F : Net) (S : Quick) (n : Nat) : Bool :=
  decide (0 < n) && decide (n ≤ 65536) && (List.range n).all fun y => rowOK F S n y && capOK F S y &&
    (List.range 5).all fun j => decide (at' F.suc (5*y+j) < n)
end Priced
