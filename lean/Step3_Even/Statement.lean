/-
# Step 3 — The statement: suitable bands and construction of the board

This file transcribes into Lean Section 6 of the article (the even
orders), with the vocabulary used there: *band*,
*free* colour, *suitable* band. It contains no proof.

This is the file to review for this step: the theorem proved in
`Theorem.lean` is exactly about what is written here.

It imports only the definitions of step 0.

## How to read the formulas

n is even; `n / 2` is half of n, denoted h in the article. Everything is written
in the natural numbers, where subtraction stops at zero. To remain
faithful to the computations modulo n, we add n before subtracting:

| Article           | here                      | valid because     |
|-------------------|---------------------------|-------------------|
| `[x]`             | `x % n`                   |                   |
| `[n − 2 − b(l)]`  | `(2 * n - 2 - b l) % n`   | `b l < n`         |
| `[b(l) − l]`      | `(b l + n - l) % n`       | `l < n`           |
| `[b(l) + l]`      | `(b l + l) % n`           |                   |
| `[c − b(l)]`      | `(c + n - b l) % n`       | `b l < n`         |
| `[i − 1]`         | `(i + n - 1) % n`         | `1 ≤ n`           |
| `[i + h − 1]`     | `(i + n / 2 - 1) % n`     | `1 ≤ h`           |
| class `1 − t`     | `(n / 2 + 1 - t) % (n / 2)` | `t ≤ h`         |

The article calls this sequence `b` (Sections 6 and 7); we keep `b`.
-/
import Step0_Definitions.Colouring

namespace Queens.EvenOrders

/-! ## 1. Bands -/

/--
`b` is a **band** of order `n`.

`b` is a function from the integers to the integers; only its values on the
rows `1, …, n − 2` matter. "`l` is a row of the band" is written
`1 ≤ l` and `l ≤ n - 2`.
-/
structure Band (n : Nat) (b : Nat → Nat) : Prop where
  /-- n is even -/
  even : n % 2 = 0
  /-- n ≥ 4 -/
  n_min : 4 ≤ n
  /-- the values of `b` are columns: they lie in {0, …, n−1} -/
  values : ∀ l, 1 ≤ l → l ≤ n - 2 → b l < n
  /-- (P1), or (B1): b(n−1−l) = [n−2−b(l)] -/
  B1 : ∀ l, 1 ≤ l → l ≤ n - 2 → b (n - 1 - l) = (2 * n - 2 - b l) % n
  /-- (P2), or (B2): the values b(l) are all distinct… -/
  B2_b : ∀ l, 1 ≤ l → l ≤ n - 2 → ∀ l', 1 ≤ l' → l' ≤ n - 2 →
    b l = b l' → l = l'
  /-- … so are the values [b(l) − l]… -/
  B2_delta : ∀ l, 1 ≤ l → l ≤ n - 2 → ∀ l', 1 ≤ l' → l' ≤ n - 2 →
    (b l + n - l) % n = (b l' + n - l') % n → l = l'
  /-- … and so are the values [b(l) + l]. -/
  B2_sigma : ∀ l, 1 ≤ l → l ≤ n - 2 → ∀ l', 1 ≤ l' → l' ≤ n - 2 →
    (b l + l) % n = (b l' + l') % n → l = l'

/-! ## 2. Suitable bands

In row `l` of the band, the colour `i` is in column
`[b(l) + i]`. It still has two cells to occupy, in rows 0 and n−1.
With "option A" (the "direct placement" of the article), these are the
cells (0, [i−1]) and (n−1, [i+h−1]).
-/

/--
The colour `i` is **free**: with option A, neither of its two border
cells attacks a cell of colour `i` of the band.
-/
def Free (n : Nat) (b : Nat → Nat) (i : Nat) : Prop :=
  ∀ l, 1 ≤ l → l ≤ n - 2 →
    ¬ attack 0 ((i + n - 1) % n) l ((b l + i) % n) ∧
    ¬ attack (n - 1) ((i + n / 2 - 1) % n) l ((b l + i) % n)

/-- The **class** `t` (t from 0 to h−1) consists of the colours `t` and `t + h`.
It is free if both of its colours are. -/
def FreeClass (n : Nat) (b : Nat → Nat) (t : Nat) : Prop :=
  Free n b t ∧ Free n b (t + n / 2)

/-- The class **associated** with the class `t`: it is the class `1 − t`,
modulo h. -/
def associated (n t : Nat) : Nat := (n / 2 + 1 - t) % (n / 2)

/--
The band `b` is **suitable**: in each pair of associated classes,
one of the two is free.

(When h is odd, one class is its own associated class: the condition then
says that it is free.)
-/
def Suitable (n : Nat) (b : Nat → Nat) : Prop :=
  Band n b ∧ ∀ t, t < n / 2 → FreeClass n b t ∨ FreeClass n b (associated n t)

/-! ## 3. The construction

For each class `t` we choose option A (`T t = true`) or option B
(`T t = false`). The choice is **valid** if a class that takes option A
is free, and if the associated class of a class that takes option B is free.
-/

/-- The choice `T` is valid for the band `b`. -/
def ValidChoice (n : Nat) (b : Nat → Nat) (T : Nat → Bool) : Prop :=
  ∀ t, t < n / 2 →
    (T t = true → FreeClass n b t) ∧
    (T t = false → FreeClass n b (associated n t))

/--
The colour of the cell `(l, c)`.

- Row 0: `c + 1` if the class of `c + 1` takes option A, `c + 1 + h`
  otherwise.
- Row n−1: the other way round.
- Rows 1 to n−2 (the band): `c − b(l)`.

All of this modulo n. This is the "explicit form of the border rows" of
the article, Section 6: with option A, the colour `i` is at (0, [i−1]) and at
(n−1, [i+h−1]); with option B, at (0, [i+h−1]) and at (n−1, [i−1]).
-/
def colour (n : Nat) (b : Nat → Nat) (T : Nat → Bool) (l c : Nat) : Nat :=
  (if l = 0 then
     (if T ((c + 1) % (n / 2)) then c + 1 else c + 1 + n / 2)
   else if l = n - 1 then
     (if T ((c + 1) % (n / 2)) then c + 1 + n / 2 else c + 1)
   else
     c + n - b l) % n

/--
The board viewed as an `n × n` board in `n` colours, in the sense of step 0.
(`hn : 0 < n` only serves to say that a remainder modulo `n` is less
than `n`.)
-/
def board (n : Nat) (b : Nat → Nat) (T : Nat → Bool) (hn : 0 < n)
    (l c : Fin n) : Fin n :=
  ⟨colour n b T l c, Nat.mod_lt _ hn⟩

end Queens.EvenOrders
