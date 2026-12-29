# Near-cyclic colourings of queen graphs: the $`27\times 27`$ board and all larger orders

**Sylvain Boussier, Michel Vasquez** — written with Claude (Anthropic)

> **Status of this text (29 December 2026).** This is a research text, not a
> peer-reviewed article.
>
> - **Written with an AI system.** Claude (Anthropic) drafted the proofs and the text under
>   the direction of the authors. The human authors have **not** checked the written proofs
>   line by line, and nobody outside the project has reviewed them.
> - **What is checked by machine.** The main theorem (Theorem 1.12) is proved in Lean 4
>   ([`../lean/`](../lean/)), and every colouring is verified cell by cell by an independent
>   program ([`../colourings/verify.c`](../colourings/verify.c), [`../colourings/`](../colourings/)).
> - **Independent work, no claim of priority.** On 16 December 2026 another team made public
>   a Lean proof that χ(Q_n) = n for every n ≥ 11
>   ([bprzybocki/queens-chromatic](https://github.com/bprzybocki/queens-chromatic)). The work
>   presented here was done independently and uses a different construction; see the
>   paragraph “Independent work” of the [Introduction](01-introduction.md).

## Abstract

The queen graph $`Q_n`$ has the cells of an $`n\times n`$ chessboard as vertices, two cells being adjacent when they lie in a common row, column or diagonal. Its chromatic number is at least $`n`$, with equality when $`\gcd(n,6)=1`$; for the other values of $`n`$, equality was known only for thirteen orders $`n\le 32`$ and for their multiples by integers coprime to 6, and $`n=27`$ was the smallest undecided case. We prove that $`\chi(Q_n)=n`$ for every $`n\ge 11`$; in particular $`\chi(Q_{27})=27`$. As the chromatic number is known for $`n\le 10`$, the equality $`\chi(Q_n)=n`$ holds exactly for the positive integers $`n`$ other than 2, 3, 4, 6, 8, 9 and 10. For $`n=3m`$ with $`m`$ odd we show that a permutation of $`\mathbb{Z}_n`$ satisfying four arithmetic conditions yields an $`n`$-colouring of $`Q_n`$ which coincides with a cyclic Latin square outside twelve cells, and we prove that such a permutation exists if and only if $`m\ge 7`$. For even $`n`$ not divisible by 3, a similar construction, in which only the first and the last row of the board are not cyclic, gives an $`n`$-colouring for every $`n\ge 20`$. When $`n`$ is a multiple of 6, no $`n`$-colouring is cyclic outside its first and last rows; a third construction, with two non-cyclic rows on each side of the board, allows us to prove that $`\chi(Q_n)=n`$ for every multiple of 6 from 36 on, the orders 12, 18, 24 and 30 being known. Apart from finitely many small orders and from products by integers coprime to 6, the colourings are obtained by inserting periods into one of thirty-four permutations found by computer. All colourings found by computer are given by short certificates and have been verified independently, and the main theorem has been formalised and checked in Lean 4.

**Keywords:** queen graph, graph colouring, chromatic number, $`n`$-queens problem, Latin square, orthomorphism.

**MSC 2020:** 05C15, 05B15, 05A05.

## Contents

- [1. Introduction](01-introduction.md)
- [2. Preliminaries](02-preliminaries.md)
- [3. A near-cyclic construction for odd multiples of 3](03-odd-multiples-of-3.md)
- [4. Admissible sequences](04-admissible-sequences.md)
- [5. Admissible sequences of every order](05-sequences-of-every-order.md)
- [6. Even orders](06-even-orders.md)
- [7. The even orders that admit a suitable band](07-suitable-bands.md)
- [8. Multiples of 6: insertion of periods](08-multiples-of-6.md)
- [9. Summary and open problems](09-summary-and-open-problems.md)
- [Data availability, competing interests, use of generative AI](declarations.md)
- [References](references.md)

Appendices (the certificates, as lists of integers):

- [Appendix A. Admissible sequences of small order](appendix-a-sequences-of-small-order.md)
- [Appendix B. Bands for even orders](appendix-b-bands-for-even-orders.md)
- [Appendix C. Maps for the multiples of 6](appendix-c-maps-for-multiples-of-6.md)
- [Appendix D. Base sequences](appendix-d-base-sequences.md)
- [Appendix E. Base bands](appendix-e-base-bands.md)
- [Appendix F. Base maps for the multiples of 6](appendix-f-base-maps-for-multiples-of-6.md)

## Reading notes

- The text is split into one file per section. Theorems, equations, tables and figures keep
  one numbering for the whole text, and every cross-reference is a link.
- Formulas are written for the GitHub Markdown viewer.
- The four figures are in [`figures/`](figures/).
- The certificates of the appendices are also available as plain files in
  [`../colourings/certificates/`](../colourings/certificates/).
