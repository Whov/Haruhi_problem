import TropicEval

/-!
# Gap certificates: a compact certificate for the slope of Theorem C, checked by compiled code

A chain of pieces is read in letters `(m, d, t)`: `m` full pieces, then a piece of deficit `d` left by
the seam `t`. A *perfect section* is a piece of deficit 2 followed by `k - 4` full pieces, a *short
section* has one full piece less. The only letters that need a long memory are `(k-4, 2, 4)` and
`(k-5, 2, 4)`. A state of the certificate is a node `u` of a trie of *gap words*: the word
`g₁ g₂ … g_r` stands for `g₁` perfect sections, a short one, `g₂` perfect sections, a short one, and
so on; after a node, `n` more pieces of perfect sections may follow, as long as `n ≤ lim u`. So one
step of the check covers a whole gap. Every other letter forgets the history; that this is allowed is
a small check on pairs of letters (`pairsOk`).

This file only computes. `GapSound.lean` proves that `check p D = true` implies the lower bound.
-/

namespace GapEval

open TropicEval (idc)

/-! ### Words as numbers: the functions of `TropicEval`, without numbers above `2 ^ 63` -/

/-- The powers of 16 up to `16 ^ 14`, computed once. -/
def pwT : Array Nat := #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14].map TropicEval.pw

/-- `16 ^ n`, from the table. -/
@[inline] def pw (n : Nat) : Nat := if n < 15 then pwT.getD n 0 else TropicEval.pw n

@[inline] def rotl (k c i : Nat) : Nat := let x := pw (k - i); (c % x) * pw i + c / x

/-- The place of the digit `k`, from the right. -/
def place (k : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, c => if c % 16 == k then 0 else place k n (c / 16) + 1

/-- The rotation of the word that ends with `k`. -/
@[inline] def canon (k c : Nat) : Nat := rotl k c (k - 1 - place k k c)

@[inline] def pieceAdvance (k r c : Nat) : Nat := rotl (k - 1) (c / 16) r * 16 + c % 16

@[inline] def w3Code (k y t : Nat) : Nat :=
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

def stepPiece (k d t cur : Nat) : Nat :=
  let y := pieceAdvance k (k - 2 - d) cur
  w3Code k ((y % 16) * pw (k - 1) + y / 16) t

structure P where
  k : Nat
  cn : Nat
  bn : Nat
  q : Nat

def P.A (p : P) : Nat := p.q * (p.k - 3) - p.cn

/-- The first `n` pieces of a run of perfect sections. -/
def stream (k n : Nat) : List (Nat × Nat) :=
  (List.range n).map fun i => if i % (k - 3) = 0 then (2, 4) else (0, 4)

/-- The pieces of a gap word. -/
def rawW (k : Nat) (gs : List Nat) : List (Nat × Nat) :=
  gs.flatMap fun g => stream k ((k - 3) * g + (k - 4))

def walk (k : Nat) : List (Nat × Nat) → Nat → Nat
  | [], cur => cur
  | (d, t) :: r, cur => walk k r (stepPiece k d t cur)

/-- Blocks `j1` of piece `i1` and `j2` of piece `i2` of the word `w`, followed by a piece of deficit
`dl`, lie in the same class. -/
def clash (k : Nat) (w : List (Nat × Nat)) (dl i1 j1 i2 j2 : Nat) : Bool :=
  decide (i1 < i2) && decide (i2 ≤ w.length) &&
    decide (j1 < k - 1 - (w.getD i1 (0, 0)).1) &&
    decide (j2 < k - 1 - (if i2 < w.length then (w.getD i2 (0, 0)).1 else dl)) &&
    (let e1 := walk k (w.take i1) (idc k)
     let e2 := walk k ((w.drop i1).take (i2 - i1)) e1
     canon k (pieceAdvance k j1 e1) == canon k (pieceAdvance k j2 e2))

/-- `some i < n` with `f i`. -/
def anyBelow (f : Nat → Bool) : Nat → Bool
  | 0 => false
  | n + 1 => f n || anyBelow f n

def allBelow (f : Nat → Bool) : Nat → Bool
  | 0 => true
  | n + 1 => f n && allBelow f n

/-! ### Letters other than those of the long memory -/

/-- The letter `(m, d, t)` ends a (perfect or short) section. -/
def isStd (k m d t : Nat) : Bool := d == 2 && t == 4 && Nat.ble m (k - 4)

/-- The window flag after `m` full pieces and a piece of deficit `d` (as `nextF`); `3` is `none`. -/
def nxF (f m d : Nat) : Nat :=
  if f == 1 && (Nat.ble 1 m || d == 0) then 3
  else
    let fm := if Nat.ble 1 m then 0 else f
    if d == 0 then 0 else if d == 1 then (if fm == 2 then 2 else 1) else 2

/-- The word of a letter. -/
def sym (m d t : Nat) : List (Nat × Nat) := List.replicate m (0, 4) ++ [(d, t)]

/-- The letter `a` followed by `m` full pieces and a piece of deficit `d` collides. -/
def bad (k : Nat) (a : Nat × Nat × Nat) (m d : Nat) : Bool :=
  let w := sym a.1 a.2.1 a.2.2 ++ List.replicate m (0, 4)
  let e2 := walk k w (idc k)
  let cs := (List.range (k - 1 - d)).map fun j2 => canon k (pieceAdvance k j2 e2)
  -- find the piece and its block first, then test the pair found
  anyBelow (fun i1 =>
    let e1 := walk k (w.take i1) (idc k)
    anyBelow (fun j1 => cs.contains (canon k (pieceAdvance k j1 e1)) &&
      anyBelow (fun j2 => clash k w d i1 j1 w.length j2) (k - 1)) (k - 1)) w.length

/-- One of the `m` full pieces, or the piece of deficit `d` after them, collides. -/
def bad' (k : Nat) (a : Nat × Nat × Nat) (m d : Nat) : Bool :=
  bad k a m d || anyBelow (fun m' => bad k a m' 0) m

/-- The first block of the piece after the letters `a` and `(m, d, t)` collides. -/
def badS (k : Nat) (a : Nat × Nat × Nat) (m d t : Nat) : Bool :=
  let w := sym a.1 a.2.1 a.2.2 ++ sym m d t
  let c := canon k (pieceAdvance k 0 (walk k w (idc k)))
  anyBelow (fun i1 =>
    let e1 := walk k (w.take i1) (idc k)
    anyBelow (fun j1 => canon k (pieceAdvance k j1 e1) == c && clash k w (k - 2) i1 j1 w.length 0) (k - 1))
    w.length

/-- Index of a letter with its flag. -/
def ix (k m d t f : Nat) : Nat := (((m * (k - 1)) + d) * 5 + t) * 3 + f

/-- Potentials of the letters that end no section, as `Int`; `none`: not reached. -/
abbrev Pot := Array (Option Int)

def Pot.at (T : Pot) (i : Nat) : Option Int := T.getD i none

def w (p : P) (m d : Nat) : Int := 2 * (p.q : Int) * ((m : Int) + 1) - (p.A : Int) * (d : Int)

/-- `x ≤ o`, where `none` is below everything. -/
def le? (x : Int) : Option Int → Bool
  | none => false
  | some y => decide (x ≤ y)

/-- After the score `x` with flag `f`, the letter `(m, d, t)` is covered. -/
def stepOk (p : P) (T : Pot) (x : Int) (f m d t : Nat) : Bool :=
  let g := nxF f m d
  g == 3 || (if isStd p.k m d t then decide (x + w p m d ≤ 2 * (p.cn : Int))
    else le? (x + w p m d) (T.at (ix p.k m d t g)))

/-- The last piece is covered. -/
def endOk (p : P) (x : Int) (f m d : Nat) : Bool :=
  nxF f m d != 2 || decide (x + w p m d ≤ (p.bn : Int))

def start (p : P) : Int := 2 * (p.q : Int) * ((p.k : Int) - 4)

/-- All letters `(m, d, ·)` after the letter `a` with flag `f` and score at most `x`. -/
def afterOk (p : P) (T : Pot) (a : Nat × Nat × Nat) (x : Int) (f : Nat) (std : Bool) : Bool :=
  allBelow (fun m => allBelow (fun d =>
    -- after a section the letters of the long memory are treated apart
    (allBelow (fun t => (d == 0 && t == 4) || (std && isStd p.k m d t) || stepOk p T x f m d t ||
      badS p.k a m d t) 5 &&
      ((std && d == 2 && Nat.ble m (p.k - 4)) || endOk p x f m d)) || bad' p.k a m d) (p.k - 1)) (p.k - 2)

def letterOk (p : P) (T : Pot) (m d t : Nat) : Bool :=
  if isStd p.k m d t then afterOk p T (m, d, t) (p.bn : Int) 2 true
  else allBelow (fun f => match T.at (ix p.k m d t f) with
    | none => true
    | some x => afterOk p T (m, d, t) x f false) 3

def startOk (p : P) (T : Pot) : Bool :=
  allBelow (fun d => allBelow (fun t => (d == 0 && t == 4) || stepOk p T (start p) 1 0 d t) 5 &&
    endOk p (start p) 1 0 d) (p.k - 1)

def pairsOk (p : P) (T : Pot) : Bool :=
  startOk p T && allBelow (fun m => allBelow (fun d => allBelow (fun t =>
    (d == 0 && t == 4) || letterOk p T m d t) 5) (p.k - 1)) (p.k - 2) &&
  -- two or more pieces lost in a section: back to the root
  decide ((p.bn : Int) + w p (p.k - 6) 2 ≤ 2 * (p.cn : Int)) &&
  decide (w p (p.k - 5) 2 ≤ 0)

/-! ### The trie of gap words -/

structure Data where
  N : Nat
  par : Array Nat
  gap : Array Nat
  fail : Array Nat
  lim : Array Nat
  V : Array Nat
  first : Array Nat    -- first child
  mask : Array Nat     -- which gaps have a child
  code : Array Nat     -- the entry code of the piece after the word of the node
  deriving Inhabited

namespace Data
variable (D : Data)
@[inline] def parA (u : Nat) : Nat := D.par.getD u 0
@[inline] def gapA (u : Nat) : Nat := D.gap.getD u 0
@[inline] def failA (u : Nat) : Nat := D.fail.getD u 0
@[inline] def limA (u : Nat) : Nat := D.lim.getD u 0
@[inline] def VA (u : Nat) : Nat := D.V.getD u 0
@[inline] def codeA (u : Nat) : Nat := D.code.getD u 0
end Data

/-- The number of ones. -/
@[inline] def popc (x : UInt64) : UInt64 :=
  let x := x - ((x >>> 1) &&& (0x5555555555555555 : UInt64))
  let x := (x &&& (0x3333333333333333 : UInt64)) + ((x >>> 2) &&& (0x3333333333333333 : UInt64))
  let x := (x + (x >>> 4)) &&& (0x0f0f0f0f0f0f0f0f : UInt64)
  let x := x + (x >>> 8)
  let x := x + (x >>> 16)
  (x + (x >>> 32)) &&& (0xff : UInt64)

/-- A candidate for the child of `u` with gap `g` (`0` if there is none). Not trusted. -/
@[inline] def Data.child (D : Data) (u g : Nat) : Nat :=
  let m := (D.mask.getD u 0).toUInt64
  let g := g.toUInt64
  if (m >>> g) &&& (1 : UInt64) == 1 then D.first.getD u 0 + (popc (m &&& (((1 : UInt64) <<< g) - 1))).toNat else 0

/-- The child of `u` with gap `g`, tested; `0` if there is none. -/
@[inline] def Data.kid (D : Data) (u g : Nat) : Nat :=
  let v := D.child u g
  if v != 0 && Nat.blt v D.N && D.parA v == u && D.gapA v == g then v else 0

/-- The child of the root with the largest gap at most `g`. -/
def Data.rootKid (D : Data) : Nat → Nat
  | 0 => D.kid 0 0
  | g + 1 => let v := D.kid 0 (g + 1); if v != 0 then v else D.rootKid g

/-- The state after the state `u`, then `g` perfect sections and a short one. -/
def Data.go (D : Data) (g : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, u =>
    if u == 0 then D.rootKid g
    else let v := D.kid u g; if v != 0 then v else D.go g n (D.failA u)

/-- More failure steps than any chain has. -/
def fuel : Nat := 5000

/-- The failure link of `v`. -/
def Data.goF (D : Data) (v : Nat) : Nat :=
  if D.parA v == 0 then (match D.gapA v with | 0 => 0 | g + 1 => D.rootKid g)
  else D.go (D.gapA v) fuel (D.failA (D.parA v))

/-- The gap word of a node. -/
def Data.word (D : Data) : Nat → Nat → List Nat → List Nat
  | 0, _, acc => acc
  | n + 1, u, acc => if u == 0 then acc else D.word n (D.parA u) (D.gapA u :: acc)

/-- The pieces of the word of `u`, then `lim u + 1` pieces of perfect sections, collide: the last
piece with one in the first section. The first `k - 4` pieces of any word are those of a section, and so is the next one if the
word does not begin with the gap 0. -/
def Data.ownOk (p : P) (D : Data) (u : Nat) : Bool :=
  let L := D.limA u
  let dl := if L % (p.k - 3) == 0 then 2 else 0
  let e2 := walk p.k (stream p.k L) (D.codeA u)
  let c2 := (List.range (p.k - 1 - dl)).map fun j2 => canon p.k (pieceAdvance p.k j2 e2)
  anyBelow (fun i1 => (Nat.blt i1 (L + (if u == 0 then 0 else p.k - 4)) ||
      (u != 0 && Nat.blt 0 ((D.word D.N u []).headD 1))) &&
    (let e1 := walk p.k (stream p.k i1) (idc p.k)
     anyBelow (fun j1 => Nat.blt j1 (p.k - 1 - (if i1 == 0 then 2 else 0)) &&
       c2.contains (canon p.k (pieceAdvance p.k j1 e1)) &&
       (Nat.blt i1 (p.k - 4) || Nat.blt j1 (p.k - 3) || Nat.blt 0 ((D.word D.N u []).headD 1)))
       (p.k - 1))) (p.k - 3)

/-- All conditions on the node `u`. -/
def Data.nodeOk (p : P) (D : Data) (u : Nat) : Bool :=
  let n := p.k - 3
  let L := D.limA u
  let v := D.VA u
  (u == 0 || (Nat.blt (D.parA u) u && D.failA u == D.goF u &&
    D.codeA u == walk p.k (stream p.k (n * D.gapA u + (p.k - 4))) (D.codeA (D.parA u)) &&
    (Nat.beq (D.limA (D.failA u)) L || Nat.blt (D.limA (D.failA u)) L || D.ownOk p u))) &&
  Nat.ble (v + 2 * p.cn * (L / n)) p.bn && Nat.ble (2 * p.cn) v &&
  allBelow (fun g => Nat.blt L (n * g + (n - 1)) ||
    -- the first test is quick: no potential is below that of the root
    Nat.ble (v + 2 * p.cn * (g + 1)) (2 * p.cn + 2 * p.q) ||
    Nat.ble (v + 2 * p.cn * (g + 1)) (D.VA (D.go g fuel u) + 2 * p.q)) (L / n + 1)

def Data.rootOk (p : P) (D : Data) : Bool :=
  Nat.blt 0 D.N && D.codeA 0 == idc p.k && D.ownOk p 0 && D.VA 0 == 2 * p.cn

/-- `f i` for all `i < n`, in blocks (so that the recursion stays shallow). -/
def allRange (f : Nat → Bool) (n : Nat) : Bool :=
  allBelow (fun b => allBelow (fun i => Nat.ble n (b * 4096 + i) || f (b * 4096 + i)) 4096) (n / 4096 + 1)

def check (p : P) (T : Pot) (D : Data) : Bool :=
  pairsOk p T && D.rootOk p && allRange (D.nodeOk p) D.N

/-! ### Building the arrays (nothing is proved about this part) -/

/-- The potentials of the letters that end no section, by relaxation. -/
def buildPot (p : P) : Pot := Id.run do
  let k := p.k
  let nL := (k - 2) * (k - 1) * 5
  -- `mx[a]`: the full pieces that can follow the letter `a`, `bd[a, m]`: the largest deficit that collides
  let mut mxm : Array Nat := Array.replicate nL 0
  let mut okd : Array Nat := Array.replicate (nL * (k - 1)) 0
  let mut self : Array Bool := Array.replicate nL true
  for m in [0:k - 2] do
    for d in [0:k - 1] do
      for t in [0:5] do
        if d == 0 && t == 4 then continue
        let i := (m * (k - 1) + d) * 5 + t
        if TropicEval.wordCollides k (sym m d t) then continue
        self := self.set! i false
        let mut n := 0
        for m' in [0:k - 1] do
          let mut dmin := k - 1
          for d' in [0:k - 1] do
            if d' < dmin && ([0, 1, 2, 3, 4].any fun t' =>
              !((d' == 0 && t' == 4) || TropicEval.wordCollides k (sym m d t ++ sym m' d' t'))) then dmin := d'
          okd := okd.set! (i * (k - 1) + m') dmin
          n := m' + 1
          -- another full piece must be possible
          if TropicEval.wordCollides k (sym m d t ++ sym m' 0 4) then break
        mxm := mxm.set! i n
  let mut T : Pot := Array.replicate (nL * 3) none
  let mut chg := true
  let mut first := true
  for _ in [0:200] do
    if !chg then break
    chg := false
    for i in [0:nL] do
      let a := (i / 5 / (k - 1), i / 5 % (k - 1), i % 5)
      if a.2.1 == 0 && a.2.2 == 4 then continue
      let std := isStd k a.1 a.2.1 a.2.2
      for f in [0:3] do
        let x? : Option Int := if std then (if f == 2 && first then some (p.bn : Int) else none) else T.at (i * 3 + f)
        match x? with
        | none => pure ()
        | some x =>
          for m in [0:mxm[i]!] do
            for d in [okd[i * (k - 1) + m]!:k - 1] do
              for t in [0:5] do
                if (d == 0 && t == 4) || isStd k m d t then continue
                if self.getD ((m * (k - 1) + d) * 5 + t) true then continue
                let g := nxF f m d
                if g == 3 then continue
                let y := x + w p m d
                unless le? y (T.at (ix k m d t g)) do
                  T := T.set! (ix k m d t g) (some y); chg := true
    if first then
      for d in [0:k - 1] do
        for t in [0:5] do
          if (d == 0 && t == 4) || isStd k 0 d t then continue
          let g := nxF 1 0 d
          if g == 3 then continue
          let y := start p + w p 0 d
          unless le? y (T.at (ix k 0 d t g)) do
            T := T.set! (ix k 0 d t g) (some y); chg := true
    first := false
  return T

/-- Read the words. The numbers are: a gap `g < 64` (go to a new child), `64 + 2 * j` (go `j` steps
up), `65 + 2 * l` (at most `l` pieces of perfect sections after this node). -/
def buildTrie (p : P) (s : Array Nat) : Data × Array Nat := Id.run do
  -- the trie in the order of the text
  let mut par : Array Nat := #[0]
  let mut gap : Array Nat := #[0]
  let mut own : Array Nat := #[0]
  let mut fch : Array Nat := #[0]
  let mut lch : Array Nat := #[0]
  let mut nxt : Array Nat := #[0]
  let mut u := 0
  for x in s do
    if x < 64 then
      let v := par.size
      par := par.push u; gap := gap.push x; own := own.push 0
      fch := fch.push 0; lch := lch.push 0; nxt := nxt.push 0
      let l := lch.getD u 0
      if l == 0 then fch := fch.set! u v else nxt := nxt.set! l v
      lch := lch.set! u v
      u := v
    else if x % 2 == 0 then
      for _ in [0:(x - 64) / 2] do u := par.getD u 0
    else own := own.set! u ((x - 65) / 2 + 1)
  -- level by level
  let N := par.size
  let mut old : Array Nat := (Array.mkEmpty N).push 0
  let mut par2 : Array Nat := (Array.mkEmpty N).push 0
  let mut gap2 : Array Nat := (Array.mkEmpty N).push 0
  let mut own2 : Array Nat := (Array.mkEmpty N).push (own.getD 0 0)
  let mut first : Array Nat := Array.mkEmpty N
  let mut mask : Array Nat := Array.mkEmpty N
  for i in [0:N] do
    let mut c := fch.getD (old.getD i 0) 0
    let mut mk := 0
    first := first.push old.size
    for _ in [0:64] do
      if c == 0 then break
      old := old.push c; par2 := par2.push i
      let g := gap.getD c 0
      gap2 := gap2.push g; own2 := own2.push (own.getD c 0)
      mk := mk ||| (1 <<< g)
      c := nxt.getD c 0
    mask := mask.push mk
  -- the limit of the root: the longest run of perfect sections
  let mut e := idc p.k
  let mut seen : List Nat := []
  let mut r := 0
  for i in [0:1000] do
    let c := canon p.k e
    if seen.contains c then break
    seen := c :: seen
    r := i + 1
    e := stepPiece p.k (if i % (p.k - 3) == 0 then 2 else 0) 4 e
  let mut D : Data := ⟨N, par2, gap2, #[], #[], #[], first, mask, #[]⟩
  let mut fail : Array Nat := (Array.mkEmpty N).push 0
  let mut lim : Array Nat := (Array.mkEmpty N).push r
  for v in [1:N] do
    let f := D.goF v
    D := { D with fail := #[] }
    fail := fail.push f
    let o := own2.getD v 0
    let l := lim.getD f 0
    lim := lim.push (if o == 0 then l else min l (o - 1))
    D := { D with fail := fail }
  let mut code : Array Nat := (Array.mkEmpty N).push (idc p.k)
  for v in [1:N] do
    code := code.push (walk p.k (stream p.k ((p.k - 3) * gap2.getD v 0 + (p.k - 4))) (code.getD (par2.getD v 0) 0))
  return ({ D with code := code }, lim)

/-- Number of targets kept for each node. -/
def nT : Nat := 18

/-- The targets of the largest gaps allowed at each node. -/
def buildTargets (p : P) (D : Data) : Array Nat := Id.run do
  let n := p.k - 3
  let mut t : Array Nat := Array.mkEmpty (nT * D.N)
  for u in [0:D.N] do
    let top := (D.limA u + 1) / n
    let f := D.failA u
    let ftop := (D.limA f + 1) / n
    for j in [0:nT] do
      if j < top then
        let g := top - 1 - j
        let c := if u == 0 then 0 else D.kid u g
        if c != 0 then t := t.push c
        else if u != 0 && g < ftop && ftop - 1 - g < nT then t := t.push (t.getD (nT * f + (ftop - 1 - g)) 0)
        else t := t.push (D.go g fuel u)
      else t := t.push 0
  return t

/-- The best gain that can still follow each node, by policy iteration; first with the largest gaps
only, then with all of them. -/
def solve (p : P) (D : Data) (tg : Array Nat) : Array Nat := Id.run do
  let n := p.k - 3
  let N := D.N
  let mut H : Array Nat := Array.replicate N 0
  let mut nx : Array Nat := Array.replicate N N   -- `N`: stop here
  let mut pg : Array Nat := Array.replicate N 0
  let mut st : Array Nat := Array.replicate N 0
  let mut stk : Array Nat := Array.mkEmpty 4096
  let mut all := false
  for r in [1:100000] do
    -- the values of the present choices
    let mut hm := 0
    for s in [0:N] do
      let mut x := s
      for _ in [0:N + 1] do
        if x == N || st.getD x 0 ≥ 2 * r then break
        st := st.set! x (2 * r)
        stk := stk.push x
        x := nx.getD x N
      for _ in [0:stk.size] do
        let z := stk.back!
        stk := stk.pop
        let t := p.cn * (D.limA z / n)
        let y := nx.getD z N
        let h := if y == N || st.getD y 0 != 2 * r + 1 then 0
          else H.getD y 0 + p.cn * (pg.getD z 0 + 1) - p.q
        if h < t then
          H := H.set! z t; nx := nx.set! z N
          if t > hm then hm := t
        else
          H := H.set! z h
          if h > hm then hm := h
        st := st.set! z (2 * r + 1)
    -- better choices
    let mut imp := 0
    for u in [0:N] do
      let h0 := H.getD u 0
      let mut h := h0 + p.q
      let mut bg := 0
      let mut bv := N
      let top := (D.limA u + 1) / n
      for j in [0:if all then top else min top nT] do
        let g := top - 1 - j
        let w := p.cn * (g + 1)
        if w + hm ≤ h then break
        let v := if j < nT then tg.getD (nT * u + j) 0 else D.go g fuel u
        let y := w + H.getD v 0
        if y > h then
          h := y; bg := g; bv := v
      if bv != N then
        nx := nx.set! u bv; pg := pg.set! u bg; imp := imp + 1
    if imp == 0 then
      if all then break
      all := true
  return H

def build (p : P) (ss : List String) : Data :=
  let (D, lim) := buildTrie p (TropicEval.expand (TropicEval.decodeNums ss))
  let D := { D with lim := lim }
  let H := solve p D (buildTargets p D)
  let c := 2 * p.cn + 2 * H.getD 0 0
  { D with V := H.map fun h => c - 2 * h }

/-- Build the certificate and check it. -/
def run (p : P) (ss : List String) : Bool := check p (buildPot p) (build p ss)

end GapEval
