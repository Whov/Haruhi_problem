import PSearch
import FastTable

/-! The computed part of the proof. No Mathlib here, so that it can be compiled. -/
namespace Priced
open Replay8 S8Blue.Words

def codeOf (b : Book) (i : Nat) : Nat := (b.words[i]?).getD 0

def netFOf (bk bc : Book) : Net where
  blk := (Array.range (7*bk.words.size)).map fun p => number bc (turn (codeOf bk (p/7)) (p%7))
  lst := (Array.range (7*bk.words.size)).map fun p => index bk (turn (codeOf bk (p/7)) (p%7))
  suc := (Array.range (5*bk.words.size)).map fun p => index bk (forward (codeOf bk (p/5)) (p%5))
def netBOf (bk bc : Book) : Net where
  blk := (Array.range (7*bk.words.size)).map fun p => number bc (turn (codeOf bk (p/7)) (7-p%7))
  lst := (Array.range (7*bk.words.size)).map fun p => index bk (turn (codeOf bk (p/7)) (7-p%7))
  suc := (Array.range (5*bk.words.size)).map fun p => index bk (backward (codeOf bk (p/5)) (p%5))

/-- Rows as (first vertex number, blocks). -/
abbrev Trail := List (Nat × Nat)

/-- A chain start as a list of (first vertex number, blocks), and the board it leaves. -/
def drop (S : Net) : Trail → ByteArray → ByteArray
  | [],s => s
  | (y,e)::t,s => drop S t ((List.range e).foldl (fun s i => put s (at' S.blk (7*y+i)) 0) s)

def gainAt (base : Int) (s : ByteArray) (i : Nat) : Int :=
  if look s i = 0 then 0 else gain base (look s i)

def sumTo (f : Nat → Int) : Nat → Int → Int
  | 0,a => a
  | n+1,a => sumTo f n (a + f n)

/-- A board without prices: code 1 on every block. -/
def openBoard : ByteArray := ByteArray.mk (Array.replicate 5040 1)

def deadD (S : Int) (v : Int) (_ : Unit) : Verdict := if v ≤ 0 then .cut else if S ≤ v then .fail else .go

/-- No continuation of a start keeps positive sums for `fuel` more rows, and none reaches `S`. -/
def deadN (F : Net) (A B S : Int) (fuel : Nat) (p : Trail) (z : Int) : Bool :=
  match p.getLast? with
  | some (y,e) =>
    !bad (run F (B-4) (A-7*B) (fun _ _ _ => ()) (deadD S) fuel (at' F.lst (7*y+(e-1))) z ()
      (drop F p openBoard))
  | none => false

/-- State: the start so far, last row first. Starts are looked up from `D` rows on, up to `D₂` rows. -/
def startDN (F : Net) (A B S : Int) (D D₂ ahead : Nat) (known : Trail → Bool) (v : Int) (p : Trail) : Verdict :=
  if v ≤ 0 then .cut
  else if S ≤ v then (if known p.reverse then .cut else .fail)
  else if D ≤ p.length then
    if known p.reverse || deadN F A B S ahead p.reverse v then .cut else if p.length < D₂ then .go else .fail
  else .go

/-- Every start from the row of the identity is known or dies out. -/
def completeN (F : Net) (y₀ : Nat) (A B S : Int) (D D₂ ahead fuel : Nat) (known : Trail → Bool) : Bool :=
  decide (A < S) && !bad (run F (B-4) (A-7*B) (fun p y k => (y/7,7-k)::p) (startDN F A B S D D₂ ahead known) fuel
    (at' F.lst (7*y₀+6)) A [(y₀,7)] (drop F [(y₀,7)] openBoard))

end Priced
