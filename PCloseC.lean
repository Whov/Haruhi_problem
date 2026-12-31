import PFastC

/-! The computed check of one start. -/
namespace Priced

/-- Certificate data for one start. -/
structure Cert where
  path : Trail
  A : Int
  B : Int
  G : Int
  L : Int
  /-- the gain of a block with code `t > 0` is `4 t + base` -/
  base : Nat
  prices : ByteArray

def fairAtN (F : Net) (base κ : Int) (s : ByteArray) (i : Nat) : Bool :=
  decide (sumTo (fun j => gainAt base s (at' F.blk (7*i+j))) 6 0 ≤ κ)

/-- `q` chains, or at least `q` chains if `more`. `A₀, B₀` is the price of the last minimum. -/
def closedN (F B : Net) (P : Pack) (rows : Nat) (q : Nat) (more : Bool) (A₀ B₀ : Int) (c : Cert) : Bool :=
  let s := drop F c.path c.prices
  let κ := 7*c.B - c.A
  let base : Int := c.base
  let T := sumTo (gainAt base s) 5040 0 + κ * (q - 771) + κ * c.path.length
  let U := T - c.L - (q-1) * c.G - 1
  match c.path, c.path.getLast? with
  | (y₀,e₀)::_, some (y,e) =>
    decide (1 ≤ q) && decide (0 ≤ κ) && decide (0 ≤ c.G) && decide (0 ≤ c.L) && decide (0 ≤ U) &&
    (!more || decide (c.G ≤ κ)) && decide (1 ≤ e) && decide (e₀ = 7) &&
    decide (c.prices.size = 5040) &&
    (List.range 5040).all (fun i => look c.prices i != 0 && decide (0 ≤ gain base (look c.prices i))) &&
    (List.range rows).all (fairAtN F base κ s) &&
    decide (c.base ≤ 1000) && decide (κ + c.G ≤ 1000000) &&
    !bad (gapFast64 P c.base.toUInt64 κ.toNat.toUInt64 (κ + c.G).toNat.toUInt64 720 rows s) &&
    !bad (sideScan B base (-κ) c.G c.L true A₀ B₀ 720 y₀ s) &&
    !bad (sideScan F base (-κ) c.G U false 0 0 720 (at' F.lst (7*y+(e-1))) s)
  | _,_ => false

/-! Reading certificates from text. Nothing is proved about this part: only its output is checked. -/

@[inline] def chr (a : ByteArray) (i : Nat) : Nat := if h : i < a.size then a[i].toNat - 35 else 0

/-- Number in base 90, `n` letters, highest first. -/
def num (a : ByteArray) (p : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => 90 * num a p n + chr a (p+n)

def readPath (a : ByteArray) (p : Nat) : Nat → Trail
  | 0 => []
  | n+1 => let t := num a p 3; (t / 8, t % 8) :: readPath a (p+3) n

/-- Letter `c` stands for the price `(c - 20) / 50` of a row; as a gain code at block value `B`. -/
def readPrices (a : ByteArray) (p B : Nat) : ByteArray :=
  Nat.fold 5040 (fun i _ s => s.push (Nat.toUInt8 (max 1 (chr a (p+i) + B/4 - 20)))) (ByteArray.emptyWithCapacity 5040)

/-- Vectors start at place 4, 5040 letters each; then the certificates. -/
def readCerts (a : ByteArray) : Nat → Nat → List Cert
  | 0,_ => []
  | m+1,p =>
    let v := num a p 2; let B := num a (p+2) 2; let G := num a (p+4) 3; let L := num a (p+7) 3; let n := num a (p+10) 1
    ⟨readPath a (p+11) n, 200, B, G, L, B % 4, readPrices a (4 + 5040 * v) B⟩ :: readCerts a m (p+11+3*n)

def readAll (t : String) : List Cert :=
  let a := t.toUTF8
  readCerts a (num a 2 2) (4 + 5040 * num a 0 2)

/-- Smallest `L` from a list for which both sides close (used only to write certificates). -/
def findL (F B : Net) (rows q : Nat) (B₀ : Int) (c : Cert) (Ls : List Nat) : Option Nat :=
  Ls.find? fun L =>
    let c := { c with L := (L:Int) }
    let s := drop F c.path c.prices
    let κ := 7*c.B - c.A
    let base : Int := c.base
    let T := sumTo (gainAt base s) 5040 0 + κ * (q - 771) + κ * c.path.length
    let U := T - c.L - (q-1) * c.G - 1
    match c.path, c.path.getLast? with
    | (y₀,_)::_, some (y,e) => decide (0 ≤ U) &&
      !bad (sideScan B base (-κ) c.G c.L true 200 B₀ 720 y₀ s) &&
      !bad (sideScan F base (-κ) c.G U false 0 0 720 (at' F.lst (7*y+(e-1))) s)
    | _,_ => false

end Priced
