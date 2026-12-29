/-
# Step 7 — The classical formula

Two definitions, to be reviewed: they are the two ways of writing the classical
colouring of the orders that are multiples of neither 2 nor 3.

This file imports only the definitions of step 0.

Reminder: `l` is the row, `c` the column, both from `0` to `n − 1`;
`l.val` and `c.val` are these two numbers viewed as natural numbers, and
`x % n` is the remainder of `x` modulo `n`.
-/
import Step0_Definitions.Colouring

namespace Queens

/--
**The classical formula**: the cell `(l, c)` receives the colour `c + 2l`
modulo `n`.

(The second component, `Nat.mod_lt _ l.pos`, is not a piece of data: it is the
proof that this remainder is indeed less than `n`, hence that it is a colour.)
-/
def classicalColour (n : Nat) (l c : Fin n) : Fin n :=
  ⟨(c.val + 2 * l.val) % n, Nat.mod_lt _ l.pos⟩

/--
**The formula of the article**: the cell `(l, c)` receives the colour `c − 2l`
modulo `n`. It is the "cyclic square (i, j) ↦ j − 2i" of the article
(Section 5).

To stay within the natural numbers, `−2l` is written `2(n − l)`: the two
have the same remainder modulo `n`.
-/
def articleColour (n : Nat) (l c : Fin n) : Fin n :=
  ⟨(c.val + 2 * (n - l.val)) % n, Nat.mod_lt _ l.pos⟩

end Queens
