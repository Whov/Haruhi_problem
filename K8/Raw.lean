/-!
The search as plain arithmetic on natural numbers, for the kernel. Nothing here mentions superpermutations.

A word has the number `7 * row + place`. A block is a bit `102 * k + colour`, at least 116 in the state; blocks
that occur near one word have different colours.
State: `used * 2^116 + (8191 - z) * 2^102 + u * 2^32 + (word + 1)`: the used blocks, the sum `z` so far, a counter `u`.
The 35 next rows (5 links, 7 lengths) are tested together, each in a lane of 107 bits; lane 35 tests whether `z` is above `G`.
-/
namespace K8
noncomputable section

/-- a tree of numbers, lowest bit of the index first -/
inductive T where
  | lf : Nat → T
  | nd : T → T → T

/-- evaluates `n` before it is used -/
def ev {α : Type} (n : Nat) (f : Nat → α) : α := @Nat.rec (fun _ => α) (f (nat_lit 0)) (fun m _ => f (Nat.succ m)) n

def get (t : T) : Nat → Nat := @T.rec (fun _ => Nat → Nat) (fun v _ => v)
  (fun _ _ a b x => @Nat.rec (fun _ => Nat) (a (Nat.div x (nat_lit 2))) (fun _ _ => b (Nat.div x (nat_lit 2))) (Nat.mod x (nat_lit 2))) t

/-- entry `y` of a table, `n` entries of `w` bits in a leaf -/
def rec (t : T) (w n y : Nat) : Nat :=
  Nat.land (Nat.shiftRight (ev (Nat.div y n) (get t)) (Nat.mul w (Nat.mod y n))) (Nat.sub (Nat.pow (nat_lit 2) w) (nat_lit 1))
/-- the record of row `a`: seven blocks -/
def rR (tr : T) (a : Nat) : Nat := rec tr (nat_lit 91) (nat_lit 32) a
/-- the record of word `y`: five next words -/
def rS (ts : T) (y : Nat) : Nat := rec ts (nat_lit 80) (nat_lit 64) y

/-- price of the block with bit `c` -/
def pr (PR c : Nat) : Nat := Nat.land (Nat.shiftRight PR (Nat.mul (nat_lit 12) (Nat.sub c (nat_lit 116)))) (nat_lit 4095)
def tw (c : Nat) : Nat := Nat.shiftLeft (nat_lit 1) c
/-- colour bit and price -/
def cg (PR c : Nat) : Nat := Nat.add (Nat.shiftLeft (nat_lit 1) (Nat.mod c (nat_lit 102))) (pr PR c)
/-- what a block adds to the state -/
def wd (PR c : Nat) : Nat := Nat.sub (Nat.shiftLeft (nat_lit 1) c) (Nat.shiftLeft (pr PR c) (nat_lit 102))
/-- all seven blocks of a row -/
def FM0 (r : Nat) : Nat := (Nat.lor (ev (Nat.land (Nat.shiftRight r (nat_lit 0)) (nat_lit 8191)) tw) (Nat.lor (ev (Nat.land (Nat.shiftRight r (nat_lit 13)) (nat_lit 8191)) tw) (Nat.lor (ev (Nat.land (Nat.shiftRight r (nat_lit 26)) (nat_lit 8191)) tw) (Nat.lor (ev (Nat.land (Nat.shiftRight r (nat_lit 39)) (nat_lit 8191)) tw) (Nat.lor (ev (Nat.land (Nat.shiftRight r (nat_lit 52)) (nat_lit 8191)) tw) (Nat.lor (ev (Nat.land (Nat.shiftRight r (nat_lit 65)) (nat_lit 8191)) tw) (ev (Nat.land (Nat.shiftRight r (nat_lit 78)) (nat_lit 8191)) tw)))))))
def FM (tr : T) (a : Nat) : Nat := FM0 (rR tr a)
/-- lanes 0..14: sum over the first blocks, going round -/
def Q0 (PR r : Nat) : Nat := (Nat.add (Nat.mul (ev (Nat.land (Nat.shiftRight r (nat_lit 0)) (nat_lit 8191)) (cg PR)) (nat_lit 0x800000000000000000000000001000000000000000000000000002000000000000000000000000004000000000000000000000000008000000000000000000000000010000000000000000000000000020000000000000000000000000020000000000000000000000000040000000000000000000000000080000000000000000000000000100000000000000000000000000200000000000000000000000000400000000000000000000000000800000000000000000000000000)) (Nat.add (Nat.mul (ev (Nat.land (Nat.shiftRight r (nat_lit 13)) (nat_lit 8191)) (cg PR)) (nat_lit 0x800000000000000000000000001000000000000000000000000002000000000000000000000000004000000000000000000000000008000000000000000000000000010000000000000000000000000010000000000000000000000000020000000000000000000000000040000000000000000000000000080000000000000000000000000100000000000000000000000000200000000000000000000000000400000000000000000000000000000000000000000000000000000)) (Nat.add (Nat.mul (ev (Nat.land (Nat.shiftRight r (nat_lit 26)) (nat_lit 8191)) (cg PR)) (nat_lit 0x800000000000000000000000001000000000000000000000000002000000000000000000000000004000000000000000000000000008000000000000000000000000008000000000000000000000000010000000000000000000000000020000000000000000000000000040000000000000000000000000080000000000000000000000000100000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000)) (Nat.add (Nat.mul (ev (Nat.land (Nat.shiftRight r (nat_lit 39)) (nat_lit 8191)) (cg PR)) (nat_lit 0x800000000000000000000000001000000000000000000000000002000000000000000000000000004000000000000000000000000004000000000000000000000000008000000000000000000000000010000000000000000000000000020000000000000000000000000040000000000000000000000000080000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)) (Nat.add (Nat.mul (ev (Nat.land (Nat.shiftRight r (nat_lit 52)) (nat_lit 8191)) (cg PR)) (nat_lit 0x800000000000000000000000001000000000000000000000000002000000000000000000000000002000000000000000000000000004000000000000000000000000008000000000000000000000000010000000000000000000000000020000000000000000000000000040000000000000000000000000080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)) (Nat.add (Nat.mul (ev (Nat.land (Nat.shiftRight r (nat_lit 65)) (nat_lit 8191)) (cg PR)) (nat_lit 0x800000000000000000000000001000000000000000000000000001000000000000000000000000002000000000000000000000000004000000000000000000000000008000000000000000000000000010000000000000000000000000020000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)) (Nat.mul (ev (Nat.land (Nat.shiftRight r (nat_lit 78)) (nat_lit 8191)) (cg PR)) (nat_lit 0x800000000000000000000000000800000000000000000000000001000000000000000000000000002000000000000000000000000004000000000000000000000000008000000000000000000000000010000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000))))))))
def Q (tr : T) (PR a : Nat) : Nat := Q0 PR (rR tr a)
/-- the seven rows from place `s` -/
def L0 (s q : Nat) : Nat := Nat.sub (Nat.land (Nat.shiftRight q (Nat.mul (nat_lit 107) (Nat.succ s))) (nat_lit 0x1fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff)) (Nat.mul (Nat.land (Nat.shiftRight q (Nat.mul (nat_lit 107) s)) (nat_lit 0x7ffffffffffffffffffffffffff)) (nat_lit 0x40000000000000000000000000080000000000000000000000000100000000000000000000000000200000000000000000000000000400000000000000000000000000800000000000000000000000001))
def LQ (tr : T) (PR y : Nat) : Nat := L0 (Nat.mod y (nat_lit 7)) (ev (Nat.div y (nat_lit 7)) (Q tr PR))
def FF (tr : T) (y : Nat) : Nat := ev (Nat.div y (nat_lit 7)) (FM tr)
def xL0 (tr : T) (PR r : Nat) : Nat := (Nat.add (Nat.shiftLeft (ev (Nat.land (Nat.shiftRight r (nat_lit 0)) (nat_lit 65535)) (LQ tr PR)) (nat_lit 0)) (Nat.add (Nat.shiftLeft (ev (Nat.land (Nat.shiftRight r (nat_lit 16)) (nat_lit 65535)) (LQ tr PR)) (nat_lit 749)) (Nat.add (Nat.shiftLeft (ev (Nat.land (Nat.shiftRight r (nat_lit 32)) (nat_lit 65535)) (LQ tr PR)) (nat_lit 1498)) (Nat.add (Nat.shiftLeft (ev (Nat.land (Nat.shiftRight r (nat_lit 48)) (nat_lit 65535)) (LQ tr PR)) (nat_lit 2247)) (Nat.shiftLeft (ev (Nat.land (Nat.shiftRight r (nat_lit 64)) (nat_lit 65535)) (LQ tr PR)) (nat_lit 2996))))))
/-- all next rows -/
def xL (tr ts : T) (PR y : Nat) : Nat := xL0 tr PR (rS ts y)
def xF0 (tr : T) (r : Nat) : Nat := (Nat.lor (nat_lit 0xfffc0000000000000000000000000) (Nat.lor (ev (Nat.land (Nat.shiftRight r (nat_lit 0)) (nat_lit 65535)) (FF tr)) (Nat.lor (ev (Nat.land (Nat.shiftRight r (nat_lit 16)) (nat_lit 65535)) (FF tr)) (Nat.lor (ev (Nat.land (Nat.shiftRight r (nat_lit 32)) (nat_lit 65535)) (FF tr)) (Nat.lor (ev (Nat.land (Nat.shiftRight r (nat_lit 48)) (nat_lit 65535)) (FF tr)) (ev (Nat.land (Nat.shiftRight r (nat_lit 64)) (nat_lit 65535)) (FF tr)))))))
/-- the blocks near a word, and the place of `z` -/
def xF (tr ts : T) (y : Nat) : Nat := xF0 tr (rS ts y)
def xM (tr ts : T) (PR y : Nat) : Nat := Nat.shiftLeft (Nat.add (Nat.land (xL tr ts PR y) (nat_lit 0xffffffffffffffffffffff00001fffffffffffffffffffffe00003fffffffffffffffffffffc00007fffffffffffffffffffff80000ffffffffffffffffffffff00001fffffffffffffffffffffe00003fffffffffffffffffffffc00007fffffffffffffffffffff80000ffffffffffffffffffffff00001fffffffffffffffffffffe00003fffffffffffffffffffffc00007fffffffffffffffffffff80000ffffffffffffffffffffff00001fffffffffffffffffffffe00003fffffffffffffffffffffc00007fffffffffffffffffffff80000ffffffffffffffffffffff00001fffffffffffffffffffffe00003fffffffffffffffffffffc00007fffffffffffffffffffff80000ffffffffffffffffffffff00001fffffffffffffffffffffe00003fffffffffffffffffffffc00007fffffffffffffffffffff80000ffffffffffffffffffffff00001fffffffffffffffffffffe00003fffffffffffffffffffffc00007fffffffffffffffffffff80000ffffffffffffffffffffff00001fffffffffffffffffffffe00003fffffffffffffffffffffc00007fffffffffffffffffffff80000ffffffffffffffffffffff00001fffffffffffffffffffffe00003fffffffffffffffffffffc000)) (nat_lit 0x7ffe00000000000000000000000fffc00000000000000000000001fff800000000000000000000003fff000000000000000000000007ffe00000000000000000000000fffc00000000000000000000001fff800000000000000000000003fff000000000000000000000007ffe00000000000000000000000fffc00000000000000000000001fff800000000000000000000003fff000000000000000000000007ffe00000000000000000000000fffc00000000000000000000001fff800000000000000000000003fff000000000000000000000007ffe00000000000000000000000fffc00000000000000000000001fff800000000000000000000003fff000000000000000000000007ffe00000000000000000000000fffc00000000000000000000001fff800000000000000000000003fff000000000000000000000007ffe00000000000000000000000fffc00000000000000000000001fff800000000000000000000003fff000000000000000000000007ffe00000000000000000000000fffc00000000000000000000001fff800000000000000000000003fff000000000000000000000007ffe00000000000000000000000fffc00000000000000000000001fff800000000000000000000003fff)) (nat_lit 16)
def xC (tr ts : T) (PR kap G y : Nat) : Nat := Nat.shiftLeft (Nat.add (Nat.land (xL tr ts PR y) (nat_lit 0xfffc00000000000000000000001fff800000000000000000000003fff000000000000000000000007ffe00000000000000000000000fffc00000000000000000000001fff800000000000000000000003fff000000000000000000000007ffe00000000000000000000000fffc00000000000000000000001fff800000000000000000000003fff000000000000000000000007ffe00000000000000000000000fffc00000000000000000000001fff800000000000000000000003fff000000000000000000000007ffe00000000000000000000000fffc00000000000000000000001fff800000000000000000000003fff000000000000000000000007ffe00000000000000000000000fffc00000000000000000000001fff800000000000000000000003fff000000000000000000000007ffe00000000000000000000000fffc00000000000000000000001fff800000000000000000000003fff000000000000000000000007ffe00000000000000000000000fffc00000000000000000000001fff800000000000000000000003fff000000000000000000000007ffe00000000000000000000000fffc00000000000000000000001fff800000000000000000000003fff)) (Nat.add (Nat.mul (nat_lit 0x4000000000000000000000000008000000000000000000000000010000000000000000000000000020000000000000000000000000040000000000000000000000000080000000000000000000000000100000000000000000000000000200000000000000000000000000400000000000000000000000000800000000000000000000000001000000000000000000000000002000000000000000000000000004000000000000000000000000008000000000000000000000000010000000000000000000000000020000000000000000000000000040000000000000000000000000080000000000000000000000000100000000000000000000000000200000000000000000000000000400000000000000000000000000800000000000000000000000001000000000000000000000000002000000000000000000000000004000000000000000000000000008000000000000000000000000010000000000000000000000000020000000000000000000000000040000000000000000000000000080000000000000000000000000100000000000000000000000000200000000000000000000000000400000000000000000000000000800000000000000000000000001) (Nat.sub (nat_lit 0x400000000000000000000001ffe) kap)) (Nat.shiftLeft (Nat.sub (nat_lit 0x400000000000000000000001ffe) G) (nat_lit 3745)))) (nat_lit 16)
def O36 : Nat := (nat_lit 0x20000000000000000000000000040000000000000000000000000080000000000000000000000000100000000000000000000000000200000000000000000000000000400000000000000000000000000800000000000000000000000001000000000000000000000000002000000000000000000000000004000000000000000000000000008000000000000000000000000010000000000000000000000000020000000000000000000000000040000000000000000000000000080000000000000000000000000100000000000000000000000000200000000000000000000000000400000000000000000000000000800000000000000000000000001000000000000000000000000002000000000000000000000000004000000000000000000000000008000000000000000000000000010000000000000000000000000020000000000000000000000000040000000000000000000000000080000000000000000000000000100000000000000000000000000200000000000000000000000000400000000000000000000000000800000000000000000000000001000000000000000000000000002000000000000000000000000004000000000000000000000000008000000000000000000000000010000)
def H36 : Nat := (nat_lit 0x8000000000000000000000000010000000000000000000000000020000000000000000000000000040000000000000000000000000080000000000000000000000000100000000000000000000000000200000000000000000000000000400000000000000000000000000800000000000000000000000001000000000000000000000000002000000000000000000000000004000000000000000000000000008000000000000000000000000010000000000000000000000000020000000000000000000000000040000000000000000000000000080000000000000000000000000100000000000000000000000000200000000000000000000000000400000000000000000000000000800000000000000000000000001000000000000000000000000002000000000000000000000000004000000000000000000000000008000000000000000000000000010000000000000000000000000020000000000000000000000000040000000000000000000000000080000000000000000000000000100000000000000000000000000200000000000000000000000000400000000000000000000000000800000000000000000000000001000000000000000000000000002000000000000000000000000004000000000000000000000000000000)
/-- which rows fit, bits 16 to 50; bit 51: the sum is above `G` -/
def pat (F C M S : Nat) : Nat := Nat.mod (Nat.land (Nat.sub C (Nat.land (Nat.mul (Nat.mod (Nat.land S F) (nat_lit 0x3fffffffffffffffffffffffff)) O36) M)) H36) (nat_lit 0x1fffffffffffff)

/-- sum of `wd` over the first blocks of row `a`, going round -/
def PS (tr : T) (PR a k : Nat) : Nat := @Nat.rec (fun _ => Nat) (nat_lit 0) (fun k ih => Nat.add ih (ev (Nat.land (Nat.shiftRight (rR tr a) (Nat.mul (nat_lit 13) (Nat.mod k (nat_lit 7)))) (nat_lit 8191)) (wd PR))) k
/-- change of the state for the blocks at the places `s` to `f`, and the new word -/
def DZ (tr : T) (PR kap up dn a s f : Nat) : Nat :=
  Nat.sub (Nat.add (ev (Nat.succ f) (PS tr PR a)) (Nat.add (Nat.mul kap (nat_lit 0x40000000000000000000000000)) (Nat.add (Nat.mul up (nat_lit 4294967296)) (Nat.add (Nat.mul (nat_lit 7) a) (Nat.succ (Nat.mod f (nat_lit 7)))))))
    (Nat.add (ev s (PS tr PR a)) (Nat.mul dn (nat_lit 4294967296)))
/-- the same for the row of `e + 1` blocks from the word `y`, `p = 7 * y + e` -/
def DY (tr : T) (PR kap : Nat) (up dn : Nat → Nat) (p : Nat) : Nat :=
  ev (Nat.div p (nat_lit 49)) fun a => ev (Nat.mod (Nat.div p (nat_lit 7)) (nat_lit 7)) fun s => ev (Nat.mod p (nat_lit 7)) fun e => DZ tr PR kap (up e) (dn e) a s (Nat.add s e)
def IX : Nat := (nat_lit 0x1213081405090e1522060c0a1d0f1f1619231107040d210b1c1e181003201b17021a01003f)
/-- the exponent of a power of two -/
def ii (t : Nat) : Nat := Nat.land (Nat.shiftRight IX (Nat.mul (nat_lit 8) (Nat.mod t (nat_lit 37)))) (nat_lit 255)
def D1 (tr ts : T) (PR kap : Nat) (up dn : Nat → Nat) (x1 t : Nat) : Nat :=
  @Bool.rec (fun _ => Nat) (Nat.sub (ev (ii t) fun i => ev (Nat.add (Nat.mul (nat_lit 7) (Nat.land (Nat.shiftRight (rS ts (Nat.pred x1)) (Nat.mul (nat_lit 16) (Nat.div i (nat_lit 7)))) (nat_lit 65535))) (Nat.mod i (nat_lit 7))) (DY tr PR kap up dn)) x1)
    (Nat.sub (nat_lit 65536) x1) (Nat.beq t (nat_lit 0x800000000))
/-- change of the state when the row in the lane marked in `k` is taken; the low bits of `k` are the old word -/
def DD (tr ts : T) (PR kap : Nat) (up dn : Nat → Nat) (k : Nat) : Nat := ev (Nat.shiftRight k (nat_lit 16)) (D1 tr ts PR kap up dn (Nat.land k (nat_lit 65535)))

section
variable (P : Nat → Nat → Nat) (X : Nat → Nat)

def go (r : Nat → Nat → Nat → Bool) (S' : Nat) : Bool :=
  @Nat.rec (fun _ => Bool) false (fun x _ => @Nat.rec (fun _ => Bool) true (fun m _ => r (Nat.succ x) S' (Nat.succ m)) (P x S')) (Nat.land S' (nat_lit 65535))
/-- the search over all rows marked in `c` from the state `S` at the word before `x` -/
def srch (n : Nat) : Nat → Nat → Nat → Bool :=
  @Nat.rec (fun _ => Nat → Nat → Nat → Bool) (fun _ _ _ => false) (fun _ r x S c =>
    @Bool.rec (fun _ => Bool) false (@Nat.rec (fun _ => Bool) true (fun m _ => r x S (Nat.succ m)) (Nat.sub c (Nat.gcd c (nat_lit 4503599627370496))))
      (go P r (Nat.add S (ev (Nat.add (Nat.gcd c (nat_lit 4503599627370496)) x) X)))) n
/-- a whole search from the state `S` -/
def node (n S : Nat) : Bool := go P (srch P X n) S
end

def zero (_ : Nat) : Nat := nat_lit 0
/-- stretches in the rest: no counter -/
def pN (tr ts : T) (PR kap G : Nat) (y S : Nat) : Nat := pat (ev y (xF tr ts)) (ev y (xC tr ts PR kap G)) (ev y (xM tr ts PR)) S
def xN (tr ts : T) (PR kap : Nat) : Nat → Nat := DD tr ts PR kap zero zero
/-- the rows with at most `m` blocks missing, and the top lane if `t = 1` -/
def msk (m t : Nat) : Nat := Nat.mul (Nat.add (Nat.mul (Nat.sub (nat_lit 128) (Nat.pow (nat_lit 2) (Nat.sub (nat_lit 6) m))) (nat_lit 270549121)) (Nat.mul t (nat_lit 34359738368))) (nat_lit 65536)
/-- going on to the right: the counter stays positive, the end counts from `g` on -/
def mR (b g u : Nat) : Nat := msk (Nat.div (Nat.add u (nat_lit 199)) b) (Nat.sub (nat_lit 1) (Nat.sub g u))
def cnt (S : Nat) : Nat := Nat.land (Nat.shiftRight S (nat_lit 32)) (nat_lit 1048575)
def pR (tr ts : T) (PR kap G b g : Nat) (y S : Nat) : Nat := Nat.land (pN tr ts PR kap G y S) (ev (cnt S) (mR b g))
def rise (_ : Nat) : Nat := nat_lit 200
def fall (b e : Nat) : Nat := Nat.mul b (Nat.sub (nat_lit 6) e)
def xR (tr ts : T) (PR kap b : Nat) : Nat → Nat := DD tr ts PR kap rise (fall b)
/-- going on to the left: the counter (minus the plain sum) stays at least zero -/
def mL (b u : Nat) : Nat := Nat.mul (Nat.add (Nat.mul (Nat.sub (Nat.pow (nat_lit 2) (Nat.sub (nat_lit 7) (Nat.div (Nat.sub (Nat.add (nat_lit 200) (Nat.sub b (nat_lit 1))) u) b))) (nat_lit 1)) (nat_lit 270549121)) (nat_lit 34359738368)) (nat_lit 65536)
def pL (tr ts : T) (PR kap G b : Nat) (y S : Nat) : Nat := Nat.land (pN tr ts PR kap G y S) (ev (cnt S) (mL b))
def xW (tr ts : T) (PR kap b : Nat) : Nat → Nat := DD tr ts PR kap (fall b) rise

end
end K8
