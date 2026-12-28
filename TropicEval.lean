/-!
# A collision-automaton certificate, built and checked by compiled code

This file only computes; it imports nothing beyond Lean's core. `build` turns a compressed list of
forbidden words into the arrays of a `TropicCEGAR-Macro` certificate (Stefan Djokovic's format:
trie, failure links, potentials, transitions). Nothing is proved about `build`, and nothing needs
to be: `checkAll` tests every condition that a valid certificate must satisfy, and
`LowerBounds/TropicNative.lean` proves that `checkAll p D = true` implies the lower bound.
-/

namespace TropicEval

/-! ### Words as numbers, sixteen values per digit (computable copies of `S.idc`, `S.exc`, ...) -/

/-- `16 ^ n`. -/
@[inline] def pw (n : Nat) : Nat := 1 <<< (4 * n)

/-- The code of `1 2 … n`. -/
def idc : Nat → Nat
  | 0 => 0
  | n + 1 => idc n * 16 + (n + 1)

def exc (k c : Nat) : Nat := (c % 16) * pw (k - 1) + c / 16

def doorc (k x : Nat) : Nat :=
  (x % pw (k - 2)) * 256 + (x / pw (k - 2)) % 16 * 16 + x / pw (k - 1)

def rotl (k c i : Nat) : Nat := (c % pw (k - i)) * pw i + c / pw (k - i)

def pos (k c : Nat) : Nat :=
  Nat.div (Nat.log2 (Nat.xor (Nat.land
    (Nat.lor (Nat.add (Nat.land (Nat.xor c (Nat.mul k 0x1111111111111111)) 0x7777777777777777)
      0x7777777777777777) (Nat.xor c (Nat.mul k 0x1111111111111111)))
    0x8888888888888888) 0x8888888888888888)) 4

def canon (k c : Nat) : Nat := rotl k c (k - 1 - pos k c)

/-- The third-last three digits are permuted by the seam `t`. -/
def w3Code (k y t : Nat) : Nat :=
  let base := (y % pw (k - 3)) * 4096
  let a := y / pw (k - 1)
  let b := (y / pw (k - 2)) % 16
  let c := (y / pw (k - 3)) % 16
  match t with
  | 0 => base + (a * 256 + c * 16 + b)
  | 1 => base + (b * 256 + a * 16 + c)
  | 2 => base + (b * 256 + c * 16 + a)
  | 3 => base + (c * 256 + a * 16 + b)
  | _ => base + (c * 256 + b * 16 + a)

def pieceAdvance (k r c : Nat) : Nat := rotl (k - 1) (c / 16) r * 16 + c % 16

/-- Entry code of the next piece after a piece `(d, t)` entered at `cur`. -/
def stepPiece (k d t cur : Nat) : Nat := w3Code k (exc k (pieceAdvance k (k - 2 - d) cur)) t

/-- Walk `m` full pieces `(0, 4)`. -/
def walkFull (k : Nat) : Nat → Nat → Nat
  | 0, cur => cur
  | m + 1, cur => walkFull k m (stepPiece k 0 4 cur)

/-- Walk one letter `(m, d, t)`: `m` full pieces, then the piece `(d, t)`. -/
def walkLetter (k : Nat) (s : Nat × Nat × Nat) (cur : Nat) : Nat :=
  stepPiece k s.2.1 s.2.2 (walkFull k s.1 cur)

/-! ### Sets of codes, and collisions inside short words -/

inductive Tr where
  | leaf : Tr
  | node : Tr → Nat → Tr → Tr

def Tr.mem : Tr → Nat → Bool
  | .leaf, _ => false
  | .node l key r, x =>
    bif Nat.ble key x then (bif Nat.ble x key then true else r.mem x) else l.mem x

def Tr.ins : Tr → Nat → Tr
  | .leaf, x => .node .leaf x .leaf
  | .node l key r, x => bif Nat.ble key x then .node l key (r.ins x) else .node (l.ins x) key r

def walkPieceC (k : Nat) : Nat → Nat → Tr → Bool × Nat × Tr
  | 0, cur, T => (false, cur, T)
  | 1, cur, T =>
    let cn := canon k cur
    if T.mem cn then (true, cur, T) else (false, cur, T.ins cn)
  | n + 2, cur, T =>
    let cn := canon k cur
    if T.mem cn then (true, cur, T)
    else walkPieceC k (n + 1) (doorc k (exc k cur)) (T.ins cn)

def walkWordC (k : Nat) : List (Nat × Nat) → Nat → Tr → Bool × Nat × Tr
  | [], cur, T => (false, cur, T)
  | (d, t) :: rest, cur, T =>
    let L := k - 1 - d
    let (col, endP, T') := walkPieceC k L cur T
    if col then (true, endP, T')
    else walkWordC k rest (w3Code k (exc k endP) t) T'

def wordCollides (k : Nat) (w : List (Nat × Nat)) : Bool :=
  let (col, cur, T) := walkWordC k w (idc k) Tr.leaf
  col || T.mem (canon k cur)

def expandSym (m d t : Nat) : List (Nat × Nat) := List.replicate m (0, 4) ++ [(d, t)]

/-! ### The certificate -/

structure Params where
  k : Nat
  Dt : Nat
  cn : Nat
  bn : Nat
  q : Nat
  bias : Nat

def Params.A (p : Params) : Nat := p.q * (p.k - 3) - p.cn

/-- One forbidden word: the group (its word without the last letter), the last letter, and the two
blocks that collide. -/
structure Forb where
  g : Nat
  a : Nat
  i1 : Nat
  j1 : Nat
  i2 : Nat
  j2 : Nat
  deriving Inhabited

/-- The arrays of a certificate. Potentials are shifted by `bias`; `0` means unreachable. -/
structure Data where
  nA : Nat
  V : Nat
  info : Array (Nat × Nat × Nat)
  sid : Array Nat
  d1 : Array Nat
  par : Array Nat
  sym : Array Nat
  fail : Array Nat
  fsteps : Array Nat
  flen : Array Nat
  psi : Array Nat
  mx : Array Nat
  pm : Array Nat
  ovl : Array (List Nat)
  /-- for a forbidden word without its last letter: the letters in reverse order -/
  grp : Array (List Nat)
  /-- number of pieces, and entry code after the last piece, of each group -/
  gL : Array Nat
  gE : Array Nat
  forb : Array Forb
  /-- `0`, or `i + 1` for the `i`-th letter that has children below depth one -/
  inner : Array Nat
  nI : Nat
  resV : Array Nat
  resS : Array Nat
  /-- bit of each letter in the masks -/
  bit : Array Nat
  dmask : Array Nat
  mlink : Array Nat
  own : Array (List (Nat × Nat))

inductive Edge where
  | alive (v steps : Nat)
  | dead (fid : Nat)

@[inline] def nxF (f m d : Nat) : Option Nat :=
  if f == 1 && (m ≥ 1 || d == 0) then none
  else
    let fm := if m ≥ 1 then 0 else f
    if d == 0 then some 0
    else if d == 1 then some (if fm == 2 then 2 else 1)
    else some 2

namespace Data
variable (D : Data)

@[inline] def infoAt (a : Nat) : Nat × Nat × Nat := D.info.getD a (0, 0, 0)
@[inline] def psiAt (u f : Nat) : Nat := D.psi.getD (3 * u + f) 0
@[inline] def mxAt (s f : Nat) : Nat := D.mx.getD (3 * s + f) 0
@[inline] def isD0 (u : Nat) : Bool := u != 0 && (D.infoAt (D.sym.getD u 0)).2.1 == 0
@[inline] def forbAt (i : Nat) : Forb := D.forb.getD i ⟨0, 0, 0, 0, 0, 0⟩

def findIn : List (Nat × Nat) → Nat → Option Nat
  | [], _ => none
  | (b, i) :: r, a => if b == a then some i else findIn r a

/-- Follow the marked suffixes of `u` until one forbids `a`. -/
def findFid : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | n + 1, u, a =>
    let g := D.mlink.getD u 0
    match findIn (D.own.getD g []) a with
    | some i => i
    | none => findFid n (D.fail.getD g 0) a

/-- The transition from `u` on the letter `a`. -/
def edge (u a : Nat) : Edge :=
  let i := D.inner.getD a 0
  if (D.dmask.getD u 0).testBit (D.bit.getD a 0) then .dead (D.findFid 100000 u a)
  else if i == 0 then .alive (D.d1.getD a 0) (D.flen.getD u 0)
  else .alive (D.resV.getD (u * D.nI + (i - 1)) 0) (D.resS.getD (u * D.nI + (i - 1)) 0)

end Data

/-! ### The checks -/

def allBelow (p : Nat → Bool) : Nat → Bool
  | 0 => true
  | n + 1 => if p n then allBelow p n else false

/-- `a ≤ b` for shifted potentials (`0` = unreachable). -/
@[inline] def sLe (a b : Nat) : Bool := a == 0 || (b != 0 && Nat.ble a b)

/-- `a + pos - neg ≤ b` for shifted potentials. -/
@[inline] def sStep (a pos neg b : Nat) : Bool := a == 0 || (b != 0 && Nat.ble (a + pos) (b + neg))

def failIter (F : Array Nat) : Nat → Nat → Nat
  | 0, u => u
  | n + 1, u => failIter F n (F.getD u 0)

def matchesRevPref (D : Data) : Nat → List Nat → Bool
  | _, [] => true
  | 0, _ :: _ => false
  | u, s :: rest => D.sym.getD u 0 == s && matchesRevPref D (D.par.getD u 0) rest

def endOk (p : Params) (D : Data) (u f : Nat) : Bool :=
  let x := D.psiAt u f
  if x == 0 then true
  else
    let c1 : Nat := 2 * p.q * (p.k - 4)
    let kA : Nat := if f == 2 then 1 else 2
    let okA : Bool := Nat.ble (x + 2 * p.q + c1) (p.bias + p.bn + kA * p.A)
    let okB : Bool :=
      if f == 1 || D.isD0 u then true
      else Nat.ble (x + 2 * p.q * (p.k - 2) + c1) (p.bias + p.bn + 2 * p.A)
    okA && okB

/-- The conditions on one state: structure, failure link, reset and end bounds. -/
def stateOk (p : Params) (D : Data) (u : Nat) : Bool :=
  let okStruct :=
    if u == 0 then
      sLe p.bias (D.psiAt 0 1) && (D.fail.getD 0 0 == 0)
    else
      let s := D.sym.getD u 0
      let f := D.fail.getD u 0
      let okFail :=
        if f == 0 then true
        else Nat.ble (f + 1) u && (D.sym.getD f 0 == s) &&
          (failIter D.fail (D.fsteps.getD u 0) (D.par.getD u 0) == D.par.getD f 0)
      Nat.ble (D.par.getD u 0 + 1) u && Nat.ble (s + 1) D.nA && okFail &&
      sLe (D.psiAt u 0) (D.mxAt s 0) && sLe (D.psiAt u 1) (D.mxAt s 1) &&
      sLe (D.psiAt u 2) (D.mxAt s 2)
  let rst (f : Nat) : Bool :=
    let rrows : Nat := if f == 1 || D.isD0 u then 1 else p.k - 2
    sStep (D.psiAt u f) (2 * p.q * rrows) (p.A * (p.Dt + 1)) (D.psiAt 0 2)
  let okReset := rst 0 && rst 1 && rst 2
  let okEnd := endOk p D u 0 && endOk p D u 1 && endOk p D u 2
  okStruct && okReset && okEnd

/-- `flen u` failure links lead from `u` to the root. -/
def flenOk (D : Data) (u : Nat) : Bool :=
  if u == 0 then D.flen.getD 0 0 == 0
  else Nat.ble (D.fail.getD u 0 + 1) u && D.flen.getD u 0 == D.flen.getD (D.fail.getD u 0) 0 + 1

/-- The stored transitions from `u` on the inner letters: each leads to a child of `u`, or is the one
of its failure link with one step more. So `resS` failure links lead from `u` to the parent of `resV`. -/
def resOk (D : Data) (u : Nat) : Bool :=
  allBelow (fun i =>
    let v := D.resV.getD (u * D.nI + i) 0
    let s := D.resS.getD (u * D.nI + i) 0
    if s == 0 then D.par.getD v 0 == u
    else
      let z := D.fail.getD u 0 * D.nI + i
      u != 0 && D.resV.getD z 0 == v && D.resS.getD z 0 + 1 == s) D.nI

/-- The potential of `v` covers a step on `a` from potentials `src 0, src 1, src 2`. -/
@[inline] def edgePsi (p : Params) (D : Data) (src : Nat → Nat) (a v : Nat) : Bool :=
  let (m, d, _) := D.infoAt a
  let pos : Nat := 2 * p.q * (m + 1)
  let neg : Nat := p.A * d
  let chk (f : Nat) : Bool :=
    match nxF f m d with
    | none => true
    | some nf => sStep (src f) pos neg (D.psiAt v nf)
  chk 0 && chk 1 && chk 2

def pairOk (p : Params) (D : Data) (s a : Nat) : Bool :=
  let pm := D.pm.getD (s * D.nA + a) 0
  if pm == 0 then edgePsi p D (D.mxAt s) a (D.d1.getD a 0)
  else if pm == 1 then true
  else (D.ovl.getD s []).contains a

def rootOk (p : Params) (D : Data) (a : Nat) : Bool := edgePsi p D (D.psiAt 0) a (D.d1.getD a 0)

def d1Ok (D : Data) (a : Nat) : Bool :=
  let u := D.d1.getD a 0
  Nat.ble 1 u && Nat.ble (u + 1) D.V && D.par.getD u 0 == 0 && D.sym.getD u 0 == a

/-- One transition out of `u`: an alive target has the right parent (for an inner letter this is
`resOk`), letter and potential, a dead one carries a forbidden word that ends there. -/
def overOne (p : Params) (D : Data) (u a : Nat) : Bool :=
  match D.edge u a with
  | .alive v _ =>
    Nat.ble (v + 1) D.V &&
      (if D.inner.getD a 0 == 0 then D.par.getD v 0 == 0 else Nat.ble (D.inner.getD a 0) D.nI) &&
      D.sym.getD v 0 == a && edgePsi p D (D.psiAt u) a v
  | .dead fid =>
    let w := D.forbAt fid
    Nat.ble (fid + 1) D.forb.size && w.a == a && matchesRevPref D u (D.grp.getD w.g [])

def overOk (p : Params) (D : Data) (u : Nat) : Bool :=
  if u == 0 then true else (D.ovl.getD (D.sym.getD u 0) []).all (overOne p D u)

/-- Number of pieces, and the entry code after them, of a word given in reverse order. -/
def walkRev (k : Nat) (D : Data) : List Nat → Nat × Nat
  | [] => (0, idc k)
  | a :: r =>
    let s := D.infoAt a
    let (L, e) := walkRev k D r
    (L + s.1 + 1, walkLetter k s e)

/-- The same with an accumulator: `w` in order. -/
def walkFwd (k : Nat) (D : Data) : List Nat → Nat → Nat → Nat × Nat
  | [], L, e => (L, e)
  | a :: r, L, e => let s := D.infoAt a; walkFwd k D r (L + s.1 + 1) (walkLetter k s e)

def grpOk (k : Nat) (D : Data) (g : Nat) : Bool :=
  let w := (D.grp.getD g []).reverse
  let (L, e) := walkFwd k D w 0 (idc k)
  !w.isEmpty && D.gL.getD g 0 == L && D.gE.getD g 0 == e

/-- The two named blocks of a forbidden word lie in the same class: one is in its first letter,
the other in its last letter or right after it. -/
def forbOk (k : Nat) (D : Data) (i : Nat) : Bool :=
  let w := D.forbAt i
  let g := D.grp.getD w.g []
  let a := D.infoAt (g.getLastD 0)
  let b := D.infoAt w.a
  let L := D.gL.getD w.g 0
  let e := D.gE.getD w.g 0
  let c1 := canon k (pieceAdvance k w.j1 (walkFull k w.i1 (idc k)))
  Nat.ble (w.g + 1) D.grp.size && Nat.ble w.i1 a.1 && Nat.ble L w.i2 &&
  Nat.ble (w.j1 + 1) (k - 1 - if w.i1 < a.1 then 0 else a.2.1) &&
  (if w.i2 == L + b.1 + 1 then
      w.j2 == 0 && c1 == canon k (pieceAdvance k w.j2 (walkLetter k b e))
    else
      Nat.ble w.i2 (L + b.1) && Nat.ble (w.j2 + 1) (k - 1 - if w.i2 - L < b.1 then 0 else b.2.1) &&
        c1 == canon k (pieceAdvance k w.j2 (walkFull k (w.i2 - L) e)))

def baseOk (k : Nat) : Bool :=
  wordCollides k (List.replicate (k - 2) (0, 4)) &&
  allBelow (fun t => wordCollides k [(0, t), (0, 4)]) 4

def alphaOk (p : Params) (D : Data) (m d t : Nat) : Bool :=
  if d == 0 && t == 4 then true
  else match D.sid.getD ((m * (p.Dt + 1) + d) * 5 + t) 0 with
    | 0 => wordCollides p.k (expandSym m d t)
    | a + 1 => Nat.ble (a + 1) D.nA && D.infoAt a == (m, d, t)

def forb2Ok (p : Params) (D : Data) (s : Nat) : Bool :=
  let (ms, ds, ts) := D.infoAt s
  let (col1, cur1, T1) := walkWordC p.k (expandSym ms ds ts) (idc p.k) Tr.leaf
  if col1 then true
  else allBelow (fun a =>
    if D.pm.getD (s * D.nA + a) 0 == 1 then
      let (ma, da, ta) := D.infoAt a
      let (col2, cur2, T2) := walkWordC p.k (expandSym ma da ta) cur1 T1
      col2 || T2.mem (canon p.k cur2)
    else true) D.nA

/-- Everything a valid certificate needs. -/
def checkAll (p : Params) (D : Data) : Bool :=
  Nat.ble 5 p.k && Nat.ble p.k 15 && Nat.ble 1 p.Dt && Nat.ble 1 p.q && Nat.ble 1 p.bias &&
  Nat.ble p.cn (p.q * (p.k - 5)) && Nat.ble 1 D.V &&
  baseOk p.k &&
  allBelow (fun m => allBelow (fun d => allBelow (alphaOk p D m d) 5) (p.Dt + 1)) (p.k - 2) &&
  allBelow (d1Ok D) D.nA && allBelow (rootOk p D) D.nA &&
  allBelow (fun s => allBelow (pairOk p D s) D.nA) D.nA &&
  allBelow (forb2Ok p D) D.nA &&
  allBelow (grpOk p.k D) D.grp.size && allBelow (forbOk p.k D) D.forb.size &&
  allBelow (stateOk p D) D.V && allBelow (flenOk D) D.V && allBelow (resOk D) D.V && allBelow (overOk p D) D.V

/-! ### Building the arrays (nothing is proved about this part) -/

/-- The value of a character of the certificate text. -/
def digit (c : UInt8) : Nat :=
  let c := c.toNat
  if 97 ≤ c then c - 71 else if 65 ≤ c then c - 65 else if 48 ≤ c then c + 4
  else if c == 43 then 62 else 63

/-- Numbers, five bits per character, the low digits first; a digit of 32 or more continues. -/
def decodeNums (ss : List String) : Array Nat := Id.run do
  let mut out : Array Nat := #[]
  let mut x := 0
  let mut sh := 0
  for s in ss do
    let b := s.toUTF8
    for i in [0:b.size] do
      let d := digit (b.get! i)
      if d ≥ 32 then
        x := x + ((d - 32) <<< sh); sh := sh + 5
      else
        out := out.push (x + (d <<< sh)); x := 0; sh := 0
  return out

/-- Undo the compression: a pair `(0, x)` is the symbol `x`, a pair `(n, d)` repeats `n` symbols
from distance `d`. -/
def expand (t : Array Nat) : Array Nat := Id.run do
  let mut out : Array Nat := #[]
  for i in [0:t.size / 2] do
    let n := t[2 * i]!
    let d := t[2 * i + 1]!
    if n == 0 then out := out.push d
    else
      for _ in [0:n] do
        out := out.push (out[out.size - d]!)
  return out

/-- The letters `(m, d, t)` that do not collide by themselves, in order, and their inverse. -/
def alphabet (p : Params) : Array (Nat × Nat × Nat) × Array Nat := Id.run do
  let mut info := #[]
  let mut sid := #[]
  for m in [0:p.k - 2] do
    for d in [0:p.Dt + 1] do
      for t in [0:5] do
        if (d == 0 && t == 4) || wordCollides p.k (expandSym m d t) then sid := sid.push 0
        else
          info := info.push (m, d, t)
          sid := sid.push info.size
  return (info, sid)

structure Words where
  grp : Array (List Nat)
  gL : Array Nat
  gE : Array Nat
  forb : Array Forb
  deriving Inhabited

/-- Read the words: for each group its length, its last letters with their witnesses, its letters. -/
def readWords (p : Params) (info : Array (Nat × Nat × Nat)) (s : Array Nat) : Words := Id.run do
  let mut grp : Array (List Nat) := #[]
  let mut gL := #[]
  let mut gE := #[]
  let mut forb := #[]
  let rd3 (i : Nat) : Nat := (s[i]! * 128 + s[i + 1]!) * 128 + s[i + 2]!
  let n := rd3 0
  let mut x := 3
  for g in [0:n] do
    let len := rd3 x
    let ne := s[x + 3]!
    let x0 := x + 4
    let x1 := x0 + 5 * ne
    let mut l : List Nat := []
    let mut L := 0
    let mut e := idc p.k
    for i in [0:len] do
      let a := s[x1 + i]!
      l := a :: l
      let z := info.getD a (0, 0, 0)
      L := L + z.1 + 1
      e := walkLetter p.k z e
    for j in [0:ne] do
      let y := x0 + 5 * j
      forb := forb.push ⟨g, s[y]!, s[y + 1]!, s[y + 2]!, L + s[y + 3]!, s[y + 4]!⟩
    grp := grp.push l
    gL := gL.push L
    gE := gE.push e
    x := x1 + len
  return ⟨grp, gL, gE, forb⟩

structure Trie where
  par : Array Nat
  sym : Array Nat
  /-- first child and number of children (children are consecutive) -/
  ch : Array Nat
  nch : Array Nat
  /-- node of each group -/
  node : Array Nat
  deriving Inhabited

/-- The trie of all prefixes, numbered in breadth-first order; every letter has a node at depth one. -/
def buildTrie (nA : Nat) (grp : Array (List Nat)) : Trie := Id.run do
  let mut par := #[0]
  let mut sym := #[0]
  let mut fch := #[0]
  let mut nsib := #[0]
  for a in [0:nA] do
    par := par.push 0; sym := sym.push a; nsib := nsib.push fch[0]!; fch := fch.push 0
    fch := fch.set! 0 (a + 1)
  let mut node := #[]
  for l in grp do
    let mut u := 0
    for a in l.reverse do
      if u == 0 then u := a + 1
      else
        let mut c := fch[u]!
        for _ in [0:nA] do
          if c == 0 || sym[c]! == a then break
          c := nsib[c]!
        if c == 0 then
          c := par.size
          par := par.push u; sym := sym.push a; nsib := nsib.push fch[u]!; fch := fch.push 0
          fch := fch.set! u c
        u := c
    node := node.push u
  let V := par.size
  let mut order := #[0]
  let mut new := Array.replicate V 0
  let mut par2 := #[0]
  let mut sym2 := #[0]
  let mut ch := #[]
  let mut nch := #[]
  for i in [0:V] do
    let u := order[i]!
    ch := ch.push order.size
    let mut c := fch[u]!
    let mut n := 0
    for _ in [0:nA] do
      if c == 0 then break
      new := new.set! c order.size
      order := order.push c
      par2 := par2.push i
      sym2 := sym2.push sym[c]!
      n := n + 1
      c := nsib[c]!
    nch := nch.push n
  return ⟨par2, sym2, ch, nch, node.map fun u => new[u]!⟩

/-- The child of `u` on `a`, or `0`. -/
def Trie.child (T : Trie) (u a : Nat) : Nat := Id.run do
  let c := T.ch[u]!
  for i in [0:T.nch[u]!] do
    if T.sym[c + i]! == a then return c + i
  return 0

/-- All arrays of the certificate except the potentials and what depends on them. -/
def buildAutomaton (p : Params) (ss : List String) : Data := Id.run do
  let (info, sid) := alphabet p
  let nA := info.size
  let W := readWords p info (expand (decodeNums ss))
  let T := buildTrie nA W.grp
  let V := T.par.size
  let mut d1 := Array.replicate nA 0
  for i in [0:nA] do d1 := d1.set! T.sym[i + 1]! (i + 1)
  -- letters with children below depth one
  let mut inner := Array.replicate nA 0
  let mut nI := 0
  let mut inn : Array Nat := #[]
  for u in [nA + 1:V] do
    let a := T.sym[u]!
    if inner[a]! == 0 then
      nI := nI + 1
      inner := inner.set! a nI
      inn := inn.push a
  -- a bit for each letter that ends a forbidden word
  let mut bit := Array.replicate nA 0
  let mut seen := Array.replicate nA false
  let mut nb := 1
  for w in W.forb do
    if !seen[w.a]! then
      seen := seen.set! w.a true
      bit := bit.set! w.a nb
      nb := nb + 1
  let mut own : Array (List (Nat × Nat)) := Array.replicate V []
  for i in [0:W.forb.size] do
    let w := W.forb[i]!
    let u := T.node[w.g]!
    own := own.modify u fun l => (w.a, i) :: l
  -- failure links, transitions on the inner letters, masks of forbidden letters
  let mut fail := #[0]
  let mut fsteps := #[0]
  let mut flen := #[0]
  let mut mlink := #[0]
  let mut dmask := #[0]
  let mut resV := #[]
  let mut resS := #[]
  for a in inn do
    resV := resV.push d1[a]!
    resS := resS.push 0
  for u in [1:V] do
    let q := T.par[u]!
    let a := T.sym[u]!
    let (f, st) :=
      if q == 0 then (0, 0)
      else
        let z := fail[q]! * nI + (inner[a]! - 1)
        (resV[z]!, resS[z]! + 1)
    fail := fail.push f
    fsteps := fsteps.push st
    flen := flen.push (flen[f]! + 1)
    mlink := mlink.push (if own[u]!.isEmpty then mlink[f]! else u)
    let mut m := dmask[f]!
    for (b, _) in own[u]! do m := m ||| (1 <<< bit[b]!)
    dmask := dmask.push m
    for b in inn do
      let c := if u ≤ nA && T.nch[u]! == 0 then 0 else T.child u b
      if c != 0 then
        resV := resV.push c
        resS := resS.push 0
      else
        let z := f * nI + (inner[b]! - 1)
        resV := resV.push resV[z]!
        resS := resS.push (resS[z]! + 1)
  return {
    nA := nA, V := V, info := info, sid := sid, d1 := d1, par := T.par, sym := T.sym, fail := fail,
    fsteps := fsteps, flen := flen, psi := #[], mx := #[], pm := #[], ovl := #[], grp := W.grp,
    gL := W.gL, gE := W.gE, forb := W.forb, inner := inner, nI := nI, resV := resV, resS := resS,
    bit := bit, dmask := dmask, mlink := mlink, own := own }

/-- Which pairs of letters collide. -/
def buildForb2 (p : Params) (D : Data) : Array Nat := Id.run do
  let mut pm := #[]
  for s in [0:D.nA] do
    let (ms, ds, ts) := D.infoAt s
    let (_, cur1, T1) := walkWordC p.k (expandSym ms ds ts) (idc p.k) Tr.leaf
    for a in [0:D.nA] do
      let (ma, da, ta) := D.infoAt a
      let (col2, cur2, T2) := walkWordC p.k (expandSym ma da ta) cur1 T1
      pm := pm.push (if col2 || T2.mem (canon p.k cur2) then 1 else 0)
  return pm

@[inline] def relax (st : Array Nat × Bool) (i x : Nat) : Array Nat × Bool :=
  if x > st.1.getD i 0 then (st.1.set! i x, true) else st

/-- The least potentials, by sweeps over the states. A letter of deficit `loose` or more is never
treated as forbidden. A state that its failure link dominates is skipped, and gets the maximum over
its failure chain at the end. -/
def buildPsi (p : Params) (D : Data) (pm : Array Nat) (loose fuel : Nat) : Array Nat := Id.run do
  let nA := D.nA
  let V := D.V
  let mut psi : Array Nat := (Array.replicate (3 * V) 0).set! 1 p.bias
  let mut done : Array Nat := Array.replicate (3 * V) 0
  let mut mx0 : Array Nat := Array.replicate (3 * nA) 0
  let mut mx1 : Array Nat := Array.replicate (3 * nA) 0
  let mut mxd : Array Nat := Array.replicate (6 * nA) 0
  -- steps out of each letter: inner letters; other letters
  let mut stI : Array (List (Nat × Nat × Nat × Nat)) := #[]
  let mut stO : Array (List (Nat × Nat × Nat × Nat)) := #[]
  let mut stL : Array (List (Nat × Nat × Nat × Nat)) := #[]
  for s in [0:nA] do
    for f in [0:3] do
      let mut li := []
      let mut lo := []
      let mut ll := []
      for a in [0:nA] do
        if pm[s * nA + a]! != 1 then
          let (m, d, _) := D.infoAt a
          match nxF f m d with
          | none => pure ()
          | some nf =>
            let e := (a, nf, 2 * p.q * (m + 1), p.A * d)
            if D.inner[a]! != 0 then li := e :: li
            else if d ≥ loose then ll := e :: ll
            else lo := e :: lo
      stI := stI.push li
      stO := stO.push lo
      stL := stL.push ll
  let resetNeg := p.A * (p.Dt + 1)
  for _ in [0:fuel] do
    let mut any := false
    for f in [0:3] do
      let x := psi[f]!
      if x != 0 && done[f]! != x then
        done := done.set! f x
        for a in [0:nA] do
          let (m, d, _) := D.infoAt a
          match nxF f m d with
          | none => pure ()
          | some nf =>
            let i := 3 * D.d1[a]! + nf
            let y := x + 2 * p.q * (m + 1) - p.A * d
            if y > psi[i]! then
              psi := psi.set! i y
              any := true
    for u in [1:V] do
      for f in [0:3] do
        let i := 3 * u + f
        let x := psi[i]!
        if x != 0 && done[i]! != x then
          if psi[3 * D.fail[u]! + f]! < x || D.fail[u]! == 0 then
            done := done.set! i x
            let s := D.sym[u]!
            let j := 3 * s + f
            let mk := D.dmask[u]!
            if x > mx1[j]! then mx1 := mx1.set! j x
            if mk == 0 then
              if x > mx0[j]! then mx0 := mx0.set! j x
            else
              for (a, nf, ps, ng) in stO[j]! do
                if !(mk.testBit D.bit[a]!) then
                  let i' := 3 * D.d1[a]! + nf
                  let y := x + ps - ng
                  if y > psi[i']! then
                    psi := psi.set! i' y
                    any := true
            for (a, nf, ps, ng) in stI[j]! do
              if !(mk.testBit D.bit[a]!) then
                let i' := 3 * D.resV[u * D.nI + (D.inner[a]! - 1)]! + nf
                let y := x + ps - ng
                if y > psi[i']! then
                  psi := psi.set! i' y
                  any := true
    for s in [0:nA] do
      for f in [0:3] do
        let j := 3 * s + f
        let x := mx1[j]!
        if x != 0 && mxd[j]! != x then
          mxd := mxd.set! j x
          for (a, nf, ps, ng) in stL[j]! do
            let i' := 3 * D.d1[a]! + nf
            let y := x + ps - ng
            if y > psi[i']! then
              psi := psi.set! i' y
              any := true
          let rr := if f == 1 || (D.infoAt s).2.1 == 0 then 1 else p.k - 2
          let y := x + 2 * p.q * rr - resetNeg
          if y > psi[2]! then
            psi := psi.set! 2 y
            any := true
        let x := mx0[j]!
        if x != 0 && mxd[3 * nA + j]! != x then
          mxd := mxd.set! (3 * nA + j) x
          for (a, nf, ps, ng) in stO[j]! do
            let i' := 3 * D.d1[a]! + nf
            let y := x + ps - ng
            if y > psi[i']! then
              psi := psi.set! i' y
              any := true
    if !any then break
  for u in [1:V] do
    let w := D.fail[u]!
    if w != 0 then
      for f in [0:3] do
        let y := psi[3 * w + f]!
        if y > psi[3 * u + f]! then psi := psi.set! (3 * u + f) y
  return psi

/-- The whole certificate from its text. -/
def build (p : Params) (loose fuel : Nat) (ss : List String) : Data := Id.run do
  let D := buildAutomaton p ss
  let nA := D.nA
  let mut pm := buildForb2 p D
  let psi := buildPsi p D pm loose fuel
  let mut mx : Array Nat := Array.replicate (3 * nA) 0
  for u in [1:D.V] do
    let s := D.sym[u]!
    for f in [0:3] do
      let x := psi[3 * u + f]!
      if x > mx[3 * s + f]! then mx := mx.set! (3 * s + f) x
  let D := { D with psi := psi, mx := mx }
  let mut ovl : Array (List Nat) := #[]
  for s in [0:nA] do
    let mut l := []
    for a in [0:nA] do
      if pm[s * nA + a]! != 1 && !(edgePsi p D (D.mxAt s) a (D.d1.getD a 0)) then
        l := a :: l
        pm := pm.set! (s * nA + a) 2
    ovl := ovl.push l
  return { D with pm := pm, ovl := ovl }

/-- Build a certificate from its text and check it. -/
def run (p : Params) (loose fuel : Nat) (ss : List String) : Bool := checkAll p (build p loose fuel ss)

end TropicEval
