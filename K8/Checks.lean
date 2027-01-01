import K8.Move
import K8.TabF
import K8.TabB
import K8.TabC

/-! Checks of the tables, to be evaluated once by the kernel. -/
namespace K8
set_option linter.deprecated false

def all (f : Nat → Bool) (n : Nat) : Bool := @Nat.rec (fun _ => Bool) true (fun k ih => and (f k) ih) n

theorem all_ok {f : Nat → Bool} {n : Nat} (h : all f n = true) : ∀ x < n, f x = true := by
  induction n with
  | zero => intro x hx; omega
  | succ n ih =>
    have a : and (f n) (all f n) = true := h
    rw [Bool.and_eq_true] at a
    intro x hx
    by_cases e : x = n
    · subst e; exact a.1
    · exact ih a.2 x (by omega)

theorem and_t {a b : Bool} : and a b = true ↔ a = true ∧ b = true := Bool.and_eq_true_iff
theorem or_t {a b : Bool} : or a b = true ↔ a = true ∨ b = true := by cases a <;> simp
theorem beq_t {a b : Nat} : Nat.beq a b = true ↔ a = b := ⟨Nat.eq_of_beq_eq_true, fun h => by subst h; exact Nat.beq_refl _⟩
theorem ble_t {a b : Nat} : Nat.ble a b = true ↔ a ≤ b := by rw [Nat.ble_eq]

noncomputable section
abbrev NF : Net := netOf trF tsF
/-- the rows backwards -/
def NB : Net where
  bl x i := idt trF (x/7) ((x%7+7-i)%7) - 116
  ls x i := 7*(x/7) + (x%7+7-i)%7
  sc x j := sct tsB x j

/-- the word as an octal number -/
def cw (x : Nat) : Nat := rec cd 24 128 x
def e8 (a b c d e f g h : Nat) : Nat :=
  Nat.add (Nat.mul 8 (Nat.add (Nat.mul 8 (Nat.add (Nat.mul 8 (Nat.add (Nat.mul 8 (Nat.add (Nat.mul 8 (Nat.add (Nat.mul 8 (Nat.add (Nat.mul 8 a) b)) c)) d)) e)) f)) g)) h
/-- its digits -/
def dg (x i : Nat) : Nat := Nat.mod (Nat.div (cw x) (Nat.pow 8 (Nat.sub 7 i))) 8
/-- the eight digits are evaluated first -/
def digs {α : Type} (x : Nat) (F : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → α) : α :=
  ev (dg x 0) fun a => ev (dg x 1) fun b => ev (dg x 2) fun c => ev (dg x 3) fun d => ev (dg x 4) fun e => ev (dg x 5) fun f =>
    ev (dg x 6) fun g => ev (dg x 7) fun h => F a b c d e f g h

def bit8 (a b c d e f g h : Nat) : Nat := 2^a ||| (2^b ||| (2^c ||| (2^d ||| (2^e ||| (2^f ||| (2^g ||| 2^h))))))
def is (x : Nat) (a b c d e f g h : Nat) : Bool := Nat.beq (cw x) (e8 a b c d e f g h)

/-- the words in increasing order -/
def sor (i : Nat) : Nat := rec so 16 128 i
def chkO (i : Nat) : Bool := and (Nat.ble (Nat.succ (sor i)) 40320)
  (or (Nat.beq i 40319) (Nat.ble (Nat.succ (cw (sor i))) (cw (sor (Nat.succ i)))))

/-- the word of the block `c` that starts with the first letter -/
def bw (c : Nat) : Nat := rec rp 16 128 (Nat.sub c 116)
/-- the block of a word -/
def bx (x : Nat) : Nat := idt trF (Nat.div x 7) (Nat.mod x 7)

/-- a permutation; rows and links forwards; the block -/
def chkF (x : Nat) : Bool := digs x fun a b c d e f g h =>
  and (and (Nat.beq (bit8 a b c d e f g h) 255) (is (Nat.add (Nat.mul 7 (Nat.div x 7)) (Nat.mod (Nat.succ (Nat.mod x 7)) 7)) b c d e f g a h))
  (and (and (is (sct tsF x 0) c d e f g a h b) (and (is (sct tsF x 1) c d e f g h b a) (and (is (sct tsF x 2) c d e f g a b h)
    (and (is (sct tsF x 3) c d e f g b h a) (is (sct tsF x 4) c d e f g b a h)))))
  (ev (bx x) fun q => ev (bw q) fun k => and (and (Nat.ble (Nat.succ k) 40320) (Nat.beq (bx k) q))
      (or (and (Nat.beq a 0) (is k a b c d e f g h)) (or (and (Nat.beq b 0) (is k b c d e f g h a))
      (or (and (Nat.beq c 0) (is k c d e f g h a b)) (or (and (Nat.beq d 0) (is k d e f g h a b c)) (or (and (Nat.beq e 0) (is k e f g h a b c d))
        (or (and (Nat.beq f 0) (is k f g h a b c d e)) (or (and (Nat.beq g 0) (is k g h a b c d e f)) (and (Nat.beq h 0) (is k h a b c d e f g)))))))))))

/-- links backwards -/
def chkB (x : Nat) : Bool := digs x fun a b c d e f g h =>
  and (and (is (sct tsB x 0) f h a b c d e g) (and (is (sct tsB x 1) h g a b c d e f) (and (is (sct tsB x 2) f g a b c d e h)
    (and (is (sct tsB x 3) h f a b c d e g) (is (sct tsB x 4) g f a b c d e h))))) (all (fun j => Nat.ble (Nat.succ (sct tsB x j)) 40320) 5)

/-- the blocks of a row -/
def chkI (a : Nat) : Bool := and (all (fun i => ev (idt trF a i) fun p => and (Nat.ble 116 p) (and (Nat.ble (Nat.succ p) 6848)
    (ev (Nat.mod p 102) fun q => and (Nat.ble 14 q) (all (fun i' => (Nat.beq (Nat.mod (idt trF a i') 102) q).not) i)))) 7) true

/-- colours of a row -/
def RM (a : Nat) : Nat := Nat.mod (FM trF a) (2^102-1)
/-- blocks near a word: equal colours only for equal blocks -/
def chkN (x : Nat) : Bool := all (fun j => ev (sct tsF x j) fun s => and (Nat.ble (Nat.succ s) 40320) (ev (Nat.div s 7) fun a =>
  all (fun j' => ev (Nat.div (sct tsF x j') 7) fun a' =>
    Nat.beq (Nat.mod (Nat.land (FM trF a) (FM trF a')) (2^102-1)) (Nat.land (RM a) (RM a'))) j)) 5

theorem part {f : Nat → Bool} (n k : Nat) (h : ∀ j < k, all (fun i => f (Nat.add (Nat.mul n j) i)) n = true) : ∀ x < n*k, f x = true := by
  intro x hx
  have p : 0 < n := by
    rcases Nat.eq_zero_or_pos n with z|z
    · subst z; omega
    · exact z
  have := all_ok (h (x/n) (Nat.div_lt_of_lt_mul hx)) (x%n) (Nat.mod_lt _ p)
  have e : Nat.add (Nat.mul n (x/n)) (x%n) = x := Nat.div_add_mod x n
  rwa [e] at this
end
end K8
