import PComp

/-! The gap search, fast version: packed rows and machine integers. Computed part. -/
namespace Priced

/-- Two numbers per row: 13 bits per block, first 4 blocks and last 3 blocks. -/
structure Pack where
  rows : Array Nat
  lst : Array Nat
  suc : Array Nat

@[inline] def look64 (s : ByteArray) (p : UInt64) : UInt64 :=
  if h : p.toNat < s.size then s[p.toNat].toUInt64 else 0
@[inline] def at64 (a : Array Nat) (i : Nat) : UInt64 := if h : i < a.size then a[i].toUInt64 else 0

/-- Does any prefix of the row get a sum above `kap`? -/
def liv64 (base kap b : UInt64) (w v : UInt64) (s : ByteArray) : Bool :=
  let t := look64 s (w &&& 8191)
  if t == 0 then false else let v := v + base + 4*t
  if kap < v then true else
  let w := w >>> 13
  let t := look64 s (w &&& 8191)
  if t == 0 then false else let v := v + base + 4*t
  if kap < v then true else
  let w := w >>> 13
  let t := look64 s (w &&& 8191)
  if t == 0 then false else let v := v + base + 4*t
  if kap < v then true else
  let w := w >>> 13
  let t := look64 s (w &&& 8191)
  if t == 0 then false else let v := v + base + 4*t
  if kap < v then true else
  let t := look64 s (b &&& 8191)
  if t == 0 then false else let v := v + base + 4*t
  if kap < v then true else
  let w := b >>> 13
  let t := look64 s (w &&& 8191)
  if t == 0 then false else let v := v + base + 4*t
  if kap < v then true else
  let w := w >>> 13
  let t := look64 s (w &&& 8191)
  if t == 0 then false else let v := v + base + 4*t
  if kap < v then true else false

/-- `pos - k` is the place of the last block taken when `k` blocks are left. -/
@[specialize] def ext64 (base b : UInt64) (pos : Nat) (f : Nat → UInt64 → ByteArray → ByteArray) :
    Nat → UInt64 → UInt64 → ByteArray → ByteArray
  | 0,_,_,s => s
  | k+1,w,v,s =>
    let c := w &&& 8191
    let t := look64 s c
    if t == 0 then s else
    let v' := v + base + 4*t
    let r := ext64 base b pos f k (if k == 3 then b else w >>> 13) v' (put s c.toNat 0)
    if bad r then r else
    let r := f (pos - k) v' r
    if bad r then r else put r c.toNat t.toUInt8

@[specialize] def fiveP (S : Pack) (g : Nat → ByteArray → ByteArray) (x : Nat) :
    Nat → ByteArray → ByteArray
  | 0,s => s
  | j+1,s =>
    let r := g (at' S.suc (5*x+j)) s
    if bad r then r else fiveP S g x j r

@[specialize] def row64 (S : Pack) (base kap top : UInt64) (go : Nat → UInt64 → ByteArray → ByteArray)
    (z : UInt64) (y : Nat) (s : ByteArray) : ByteArray :=
  let a := at64 S.rows (2*y)
  let b := at64 S.rows (2*y+1)
  if liv64 base kap b a z s then
    ext64 base b (7*y+6) (fun p v s =>
      if v ≤ kap then s else if top < v then ByteArray.empty else go (at' S.lst p) (v-kap) s) 7 a z s
  else s

def gapRun64 (S : Pack) (base kap top : UInt64) : Nat → Nat → UInt64 → ByteArray → ByteArray
  | 0,_,_,_ => ByteArray.empty
  | n+1,x,z,s => fiveP S (fun y s => row64 S base kap top (fun x z s => gapRun64 S base kap top n x z s) z y s) x 5 s

def gapFast64 (S : Pack) (base kap top : UInt64) (fuel : Nat) : Nat → ByteArray → ByteArray
  | 0,s => s
  | y+1,s =>
    let r := row64 S base kap top (gapRun64 S base kap top fuel) 0 y s
    if bad r then r else gapFast64 S base kap top fuel y r

def packOf (F : Net) (n : Nat) : Pack where
  rows := (Array.range (2*n)).map fun i =>
    let g := fun j => at' F.blk (7*(i/2)+j)
    if i%2 == 0 then g 0 + 8192*(g 1 + 8192*(g 2 + 8192*g 3)) else g 4 + 8192*(g 5 + 8192*g 6)
  lst := F.lst
  suc := F.suc

/-- The blocks that the search reads from a packed row. -/
def blocks64 (b : UInt64) : Nat → UInt64 → List Nat
  | 0,_ => []
  | k+1,w => (w &&& 8191).toNat :: blocks64 b k (if k == 3 then b else w >>> 13)

/-- The packed rows hold the same blocks as the table. -/
def packOK (F : Net) (S : Pack) (n : Nat) : Bool :=
  (List.range n).all fun y =>
    blocks64 (at64 S.rows (2*y+1)) 7 (at64 S.rows (2*y)) == (List.range 7).map fun j => at' F.blk (7*y+j)
end Priced
