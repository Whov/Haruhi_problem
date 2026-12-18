import Mathlib.Tactic
namespace Arith536

def e (h i : ℕ) : ℕ := (if (i = 0) then 7 else (if (i = 1) then 5 else (if (i = 2) then 6 else (if (i < ((6 * h) - 6)) then (if ((i % 3) = 0) then (i + 5) else (if ((i % 3) = 1) then (i + 6) else (i + 4))) else (if (i = ((6 * h) - 6)) then (6 * h) else (if (i = ((6 * h) - 5)) then 1 else (if (i = ((6 * h) - 4)) then ((6 * h) - 1) else (if (i = ((6 * h) - 3)) then 0 else (if (i = ((6 * h) - 2)) then 3 else (if (i = ((6 * h) - 1)) then 4 else 2))))))))))
def sm (h k : ℕ) : ℕ := (if (k = 0) then 1 else ((3 * ((2 * h) - k)) + 1))
def lg (h k : ℕ) : ℕ := (if (k = 0) then 0 else (if (k = 1) then (6 * h) else (if (k < ((2 * h) + 1)) then ((3 * ((2 * h) - k)) + 2) else (if (k = ((2 * h) + 1)) then ((6 * h) - 1) else (3 * (((4 * h) + 1) - k))))))
def sc (h i : ℕ) : ℕ := (if (i = 1) then 0 else ((2 * h) - ((i - 1) / 3)))
def lc (h i : ℕ) : ℕ := (if (i = 0) then 0 else (if (i = (6 * h)) then 1 else (if (i = ((6 * h) - 1)) then ((2 * h) + 1) else (if ((i % 3) = 2) then ((2 * h) - ((i - 2) / 3)) else (((4 * h) + 1) - (i / 3))))))
def wr (k m : ℕ) : ℕ := if k<m then k else k-m
def lpos (h i : ℕ) : ℕ := (if i % 3 = 1 then sm h (wr (sc h i + (h-2)) (2*h)) else lg h (wr (lc h i + (h-2)) (4*h+1)))
def lneg (h i : ℕ) : ℕ := (if i % 3 = 1 then sm h (wr (sc h i + (h+2)) (2*h)) else lg h (wr (lc h i + 2) (4*h+1)))
def posz (h i : ℕ) : ℕ := (if i=6*h then i else wr (i+(3*h-1)) (6*h))
def negz (h i : ℕ) : ℕ := (if i=6*h then i else wr (i+(3*h+3)) (6*h))
def negrot (h i : ℕ) : ℕ := (if (i < 2) then (i + ((6 * h) - 1)) else (i - 2))
def xbig (h k : ℕ) : ℕ := (if (k = 0) then 1 else (if (k = 1) then ((6 * h) - 1) else (if (k = 2) then (6 * h) else (if ((k % 2) = 1) then (3 * ((2 * h) - ((k - 1) / 2))) else ((3 * ((2 * h) - ((k - 2) / 2))) - 1)))))
def xbcode (h i : ℕ) : ℕ := (if (i = 1) then 0 else (if (i = ((6 * h) - 1)) then 1 else (if (i = (6 * h)) then 2 else (if ((i % 3) = 0) then ((2 * ((2 * h) - (i / 3))) + 1) else ((2 * ((2 * h) - ((i + 1) / 3))) + 2)))))
def xpow (h i : ℕ) : ℕ := (if i=0 then i else if i%3=1 then (if i=1 then xbig h (2*h) else i) else xbig h (wr (xbcode h i+2*h) (4*h+1)))

set_option maxHeartbeats 0
set_option maxRecDepth 10000

end Arith536
