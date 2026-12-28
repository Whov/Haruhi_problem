import GapEval

/-!
# A lower-bound certificate with a few stored states and an exact search behind them

The letters are those of `GapEval.lean`: a gap is a run of perfect sections closed by a short one. A certificate
is a short list of *contexts*: gap words `w` with a number `G w`, the most that can still be gained after `w`. The
check starts from every context and follows every continuation, piece by piece, as long as no rotation class is
visited twice. A continuation is finished when it has gained at most `G w - G w'` and its last gaps are those of a
context `w'`. Nothing has to be stored but the contexts; the collisions are found while searching.

This file only computes. `LazySound.lean` proves that `run p C cut = true` implies the lower bound.
-/

namespace LazyEval

open GapEval (P pieceAdvance stepPiece)

/-- A context: what can still be gained, and the gaps, the last one first. -/
structure Ctx where
  G : Int
  w : List Nat
  deriving Inhabited

/-- The place of the digit `1`, from the right. -/
def place1 : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, c => if c % 16 == 1 then 0 else place1 n (c / 16) + 1

/-- The code of a piece, up to rotation of its first `k - 1` letters. -/
@[inline] def key (k x : Nat) : Nat := pieceAdvance k (k - 2 - place1 (k - 2) (x / 16)) x

@[inline] def hash (ky : Nat) : Nat :=
  let h := ky.toUInt64 * (0x9E3779B1 : UInt64)
  ((h ^^^ (h >>> 32)) &&& (0x7fff : UInt64)).toNat

/-- `0`: the key is in the table; `s + 1`: the place `s` is free, or outside the table. -/
def find (T : Array Nat) (ky : Nat) : Nat → Nat → Nat
  | 0, _ => T.size + 1
  | n + 1, h =>
    let v := T.getD h 0
    if v == 0 then h + 1 else if v == ky then 0 else find T ky n (if h + 1 == T.size then 0 else h + 1)

/-- Places looked at in the table for one key. -/
def probes (k : Nat) : Nat := 48 + k

/-- The kind of a letter `4 * g + e`: after `g` perfect sections comes a section that lost `e + 1` pieces
(`e < 3`), or an irregular one (`e = 3`): pieces of deficit 2 and 1, then `k - 4` full ones. -/
@[inline] def kind (l : Nat) : Nat := l % 4

/-- `w` is empty or the end of `gs`, where the first letter of `w` (its last entry) may begin with fewer perfect
sections. -/
def sufR : List Nat → List Nat → Bool
  | [], _ => true
  | [a], b :: _ => Nat.ble a b && kind a == kind b
  | a :: r, b :: s => a == b && sufR r s
  | _ :: _, [] => false

/-- One of the contexts takes over. -/
def coveredL (Gu : Int) (gs : List Nat) (b : Int) : List Ctx → Bool
  | [] => false
  | c :: r => (decide (b + c.G ≤ Gu) && sufR c.w gs) || coveredL Gu gs b r

/-- The contexts that may take over after a given last letter. -/
def index (C : List Ctx) : Array (List Ctx) :=
  (Array.range 256).map fun l => C.filter fun c => match c.w with
    | [] => true
    | [a] => Nat.ble a l && kind a == kind l
    | a :: _ => a == l

/-- A context takes over. -/
def covered (Gu : Int) (gs : List Nat) (b : Int) (A : Array (List Ctx)) : Bool :=
  match gs with
  | [] => false
  | l :: _ => coveredL Gu gs b (A.getD l [])

/-- A continuation left for later: its gaps (the last one first), the gain so far and the number `G` of the
context it belongs to. -/
structure Job where
  gs : List Nat
  a : Int
  Gu : Int
  deriving Inhabited

structure Res where
  ok : Bool
  T : Array Nat
  acc : List Job
  deriving Inhabited

/-- The deficit of the piece `i` of a section; from `i = k - 3` on, the section is an irregular one, of which the
piece of deficit 2 is done. -/
@[inline] def dOf (k i : Nat) : Nat := if i == 0 then 2 else if i == k - 3 then 1 else 0

/-- The kind of the letter that may end after piece `i`; `4`: none. -/
@[inline] def closeE (k i : Nat) : Nat :=
  if i + 7 == 2 * k then 3 else if Nat.ble (k - 6) (i + 1) && Nat.ble (i + 1) (k - 4) then k - 5 - i else 4

/-- Half the score of an irregular section, rounded up. -/
def xw (p : P) : Int := (3 * (p.cn : Int) + 2 * (p.q : Int) - (p.q : Int) * ((p.k : Int) - 3) + 1) / 2

/-- Half the score of the letter `4 * z + e`. -/
@[inline] def gain (p : P) (z e : Nat) : Int :=
  if e == 3 then (p.cn : Int) * (z : Int) + xw p else (p.cn : Int) * ((z : Int) + 1) - (p.q : Int) * ((e : Int) + 1)

/-- The search. State: `d` more letters before a continuation is left for later, the letters `gs`, then `z` perfect
sections and `i` pieces, the code `x` of the next piece, the gain `a` up to `gs`, the table `T` of all pieces. -/
def ext (p : P) (A : Array (List Ctx)) (Gu : Int) : Nat → Nat → List Nat → Nat → Nat → Nat → Int → Array Nat → List Job → Res
  | 0, _, _, _, _, _, _, T, acc => ⟨false, T, acc⟩
  | f + 1, d, gs, z, i, x, a, T, acc =>
    let ky := key p.k x
    let s := find T ky (probes p.k) (hash ky)
    if s == 0 then ⟨decide (a + (p.cn : Int) * (z : Int) ≤ Gu), T, acc⟩
    else
      let T := T.setIfInBounds (s - 1) ky
      let x' := stepPiece p.k (dOf p.k i) 4 x
      let e := closeE p.k i
      -- a letter ends here
      let r : Res :=
        if e == 4 then ⟨true, T, acc⟩
        else
          let b := a + gain p z e
          let gs' := (4 * z + e) :: gs
          if covered Gu gs' b A then ⟨true, T, acc⟩
          else if d == 0 then ⟨true, T, ⟨gs', b, Gu⟩ :: acc⟩
          else ext p A Gu f (d - 1) gs' 0 0 x' b T acc
      if r.ok then
        -- an irregular section begins here
        let r1 : Res :=
          if i == 0 then
            if covered Gu ((4 * z + 3) :: gs) (a + gain p z 3) A then r
            else ext p A Gu f d gs z (p.k - 3) x' a r.T r.acc
          else r
        if r1.ok then
          let r2 : Res :=
            if i + 7 == 2 * p.k then r1
            else if i + 1 == p.k - 3 then ext p A Gu f d gs (z + 1) 0 x' a r1.T r1.acc
            else ext p A Gu f d gs z (i + 1) x' a r1.T r1.acc
          ⟨r2.ok, r2.T.setIfInBounds (s - 1) 0, r2.acc⟩
        else ⟨false, r1.T, r1.acc⟩
      else ⟨false, r.T, r.acc⟩

/-- The pieces of the letter `4 * g + e`. -/
def lpieces (k l : Nat) : List (Nat × Nat) :=
  if kind l = 3 then GapEval.stream k ((k - 3) * (l / 4) + 1) ++ (1, 4) :: List.replicate (k - 4) (0, 4)
  else GapEval.stream k ((k - 3) * (l / 4) + (k - 4 - kind l))

/-- Put the pieces `w` into the table. -/
def loadW (k : Nat) : List (Nat × Nat) → Nat → Array Nat → Nat × Array Nat
  | [], x, T => (x, T)
  | (d, t) :: w, x, T =>
    let ky := key k x
    let s := find T ky (probes k) (hash ky)
    loadW k w (stepPiece k d t x) (if s == 0 then T else T.setIfInBounds (s - 1) ky)

/-- The empty table. -/
def table0 : Array Nat := Array.replicate 32768 0

/-- The table and the next piece after a word (the last letter first). -/
def load (k : Nat) : List Nat → Nat × Array Nat
  | [] => (TropicEval.idc k, table0)
  | g :: r => let (x, T) := load k r; loadW k (lpieces k g) x T

/-- More steps than any search has on one path. -/
def fuel (k : Nat) : Nat := 1000000 + k

/-- The search from a context, cut after `cut` gaps. -/
def first (p : P) (A : Array (List Ctx)) (cut : Nat) (c : Ctx) : Bool × List Job :=
  let (x, T) := load p.k c.w
  let r := ext p A c.G (fuel p.k) cut c.w 0 0 x 0 T []
  (r.ok, r.acc)

/-- The search of a continuation left for later. -/
def later (p : P) (A : Array (List Ctx)) (j : Job) : Bool :=
  let (x, T) := load p.k j.gs
  let r := ext p A j.Gu (fuel p.k) (fuel p.k) j.gs 0 0 x j.a T []
  r.ok && r.acc.isEmpty

/-- `f` on all elements, each in its own task. -/
def allPar {α : Type} (f : α → Bool) (l : List α) : Bool :=
  (l.map fun a => Task.spawn fun _ => f a).all Task.get

/-- All continuations of all contexts are covered. -/
def search (p : P) (C : List Ctx) (cut : Nat) : Bool :=
  let A := index C
  let rs := C.map (first p A cut)
  rs.all (·.1) && allPar (later p A) (rs.flatMap (·.2))

/-- A context with no gaps, from which `p.bn` covers everything. -/
def rootOk (p : P) (C : List Ctx) : Bool :=
  C.any fun c => c.w.isEmpty && decide (2 * (p.cn : Int) + 2 * c.G ≤ (p.bn : Int))

/-! ### Letters other than those of the long memory -/

open GapEval (Pot nxF isStd w start stepOk endOk startOk allBelow bad' badS le? ix sym)

/-- As `GapEval.afterOk`, but the letters with `ex` and the ends with `exE` are treated apart. -/
def afterG (p : P) (T : Pot) (a : Nat × Nat × Nat) (x : Int) (f : Nat) (ex : Nat → Nat → Nat → Bool)
    (exE : Nat → Nat → Bool) : Bool :=
  allBelow (fun m => allBelow (fun d =>
    (allBelow (fun t => (d == 0 && t == 4) || ex m d t || stepOk p T x f m d t || badS p.k a m d t) 5 &&
      (exE m d || endOk p x f m d)) || bad' p.k a m d) (p.k - 1)) (p.k - 2)

/-- The letter that begins an irregular section. -/
def isIrr (m d t : Nat) : Bool := m == 0 && d == 1 && t == 4

def letterOk (p : P) (T : Pot) (m d t : Nat) : Bool :=
  if isStd p.k m d t then afterG p T (m, d, t) (p.bn : Int) 2 (fun m d t => isStd p.k m d t || isIrr m d t)
    (fun m d => d == 2 && Nat.ble m (p.k - 4))
  else allBelow (fun f => match T.at (ix p.k m d t f) with
    | none => true
    | some x => afterG p T (m, d, t) x f (fun m' d' t' => m == p.k - 4 && d == 2 && isIrr m' d' t')
        (fun _ _ => false)) 3

/-- After a section and the letter `(0, 1, 4)` only `(k - 4, 2, 4)` needs the long memory. -/
def irrOk (p : P) (T : Pot) : Bool :=
  afterG p T (0, 1, 4) ((p.bn : Int) + w p 0 1) 2 (fun m d t => m == p.k - 4 && d == 2 && t == 4) (fun _ _ => false)

/-- After the letters `(k - 4, 2, t)`, `t < 4`, and `(0, 1, 4)` there is at most one full piece. -/
def irr2Ok (p : P) (T : Pot) : Bool :=
  allBelow (fun t => allBelow (fun f => match T.at (ix p.k (p.k - 4) 2 t f) with
    | none => true
    | some x => f == 2 &&
        TropicEval.wordCollides p.k (sym (p.k - 4) 2 t ++ sym 0 1 4 ++ List.replicate 2 (0, 4)) &&
        afterG p T (0, 1, 4) (x + w p 0 1) 2 (fun m _ _ => Nat.ble 2 m) (fun m _ => Nat.ble 2 m)) 3) 4

/-- The letters that do not need the long memory. -/
def pairsOk (p : P) (T : Pot) : Bool :=
  startOk p T && allBelow (fun m => allBelow (fun d => allBelow (fun t =>
    (d == 0 && t == 4) || letterOk p T m d t) 5) (p.k - 1)) (p.k - 2) && irrOk p T && irr2Ok p T &&
  -- four or more pieces lost in a section: back to the root
  decide ((p.bn : Int) + w p (p.k - 8) 2 ≤ 2 * (p.cn : Int)) &&
  decide (w p (p.k - 5) 2 ≤ 0)

/-- The whole check: the letters of a short memory (`pairsOk`) and the search. -/
def check (p : P) (T : Pot) (C : List Ctx) (cut : Nat) : Bool :=
  pairsOk p T && rootOk p C && search p C cut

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
                if (d == 0 && t == 4) || isStd k m d t || ((std || (a.1 == k - 4 && a.2.1 == 2)) && isIrr m d t) then continue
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

def run (p : P) (C : List Ctx) (cut : Nat) : Bool := check p (buildPot p) C cut

end LazyEval
