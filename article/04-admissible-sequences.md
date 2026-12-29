<a id="sec-search"></a>

# 4. Admissible sequences

Theorem [3.3](03-odd-multiples-of-3.md#thm-construction) reduces the search for an $`n`$-colouring, which involves $`n^2`$ cells, to the search for a permutation subject to conditions that can be tested in linear time. By (A1) such a permutation is determined by the $`(n-5)/2`$ values $`a(2),\dots,a((n-3)/2)`$, since $`a((n-1)/2)=(n-1)/2`$.

<a id="sec-enum"></a>

## 4.1. Small orders and exhaustive enumeration

<a id="prop-small"></a>

> **Proposition 4.1.** There is no admissible sequence of order 9 or 15.

*Proof.* By (A1), $`\delta_a(n-1-i)=-\delta_a(i)`$ for every $`i`$; in particular $`\delta_a((n-1)/2)=0`$ and $`\delta_a(n-1)=-a(0)`$. If $`m=3`$ then $`a(0)=0`$, so $`\delta_a(n-1)=\delta_a(0)`$, contradicting (A2). If $`m=5`$ then $`a(0)-1=0`$, so $`i_2=(n-1)/2=7<2m+2`$, contradicting (A4). ∎

For $`n=9`$ this is of course consistent with $`\chi(Q_9)=10`$. For $`n=15`$ it shows that the 15-colourings of \[[21](references.md#ref-Vasquez2006)\] are of a different nature.

For $`m\ge 7`$ we enumerated all admissible sequences by backtracking: the rows $`i=2,3,\dots,(n-3)/2`$ are processed in this order, the values $`a(i)`$ and $`a(n-1-i)=n-1-a(i)`$ being assigned simultaneously, with three arrays recording the values already taken by $`a`$, $`\delta_a`$ and $`\sigma_a`$, and with (A4) tested as soon as the value $`a(1)`$ or $`a(0)-1`$ is produced by $`\delta_a`$. The results are given in Table [1](#tab-enum). For every sequence produced, the square $`L^{\!*}`$ was built and checked to be an $`n`$-colouring, independently of Theorem [3.3](03-odd-multiples-of-3.md#thm-construction).

<a id="tab-enum"></a>

**Table 1.** Number of admissible sequences of order $`n=3m`$, obtained by exhaustive search (one core of an Apple M5 Pro processor).

| $`m`$ | $`n`$ | admissible sequences | search nodes | time |
|--:|--:|--:|--:|--:|
| 3 | 9 | 0 | — | — |
| 5 | 15 | 0 | — | — |
| 7 | 21 | 1 | 534 | $`<0.01`$ s |
| 9 | 27 | 38 | $`73\,903`$ | $`<0.01`$ s |
| 11 | 33 | $`1\,504`$ | $`21\,827\,498`$ | $`1.9`$ s |
| 13 | 39 | $`162\,215`$ | $`10\,955\,827\,340`$ | 21 min |

The number of admissible sequences grows quickly, and exhaustive enumeration is out of reach beyond $`m=13`$; the same program still returns a first admissible sequence within a minute for $`m=15`$ and $`m=17`$.

<a id="sec-ls"></a>

## 4.2. Local search

For larger orders we used a stochastic local search in the spirit of the conflict-minimisation heuristics for the $`n`$-queens problem \[[34](references.md#ref-SosicGu1994)\]. The search space is the set of permutations satisfying (A1). The cost of a permutation is the number of violated requirements: the number of coincidences among the values of $`\delta_a`$, plus the number of coincidences among the values of $`\sigma_a`$ on rows $`0,\dots,n-3`$ (the two forbidden values of (A3) counting as already taken), plus the number of violations of (A4). A move either replaces $`a(i)`$ by $`n-1-a(i)`$ for one row $`2\le i\le (n-3)/2`$, or exchanges the values of two such rows, possibly composed with $`v\mapsto n-1-v`$; the symmetric rows are updated accordingly, so that (A1) is preserved. Half of the moves are applied to a row that currently takes part in a violation. A move that changes the cost by $`\Delta`$ is accepted with probability $`\min(1,e^{-\Delta/T})`$, as in the Metropolis algorithm \[[35](references.md#ref-Metropolis1953), [36](references.md#ref-Kirkpatrick1983)\], with a constant temperature $`T=0.36`$; values between $`0.34`$ and $`0.40`$ performed best. The search stops when the cost is zero.

This search produced an admissible sequence for every order $`n\equiv 3\pmod 6`$ with $`21\le n\le183`$. The seventeen sequences that are needed in Section [5](05-sequences-of-every-order.md#sec-infinite), of orders $`n\le 129`$, are listed in [Appendix A](appendix-a-sequences-of-small-order.md#app-odd) (for $`n=27`$, it is the sequence [(2)](#eq-a27) below); conditions (A1)–(A4) can be checked directly on each of them. On one core of an AMD EPYC 7763 server, a successful run takes about a second or less for $`n\le 57`$, between one second and one minute for $`63\le n\le 87`$, and between thirty seconds and ten minutes for $`93\le n\le 183`$; the number of moves ranges from about $`10^6`$ ($`n=39`$) to $`6\times 10^9`$ ($`n=141`$). These figures vary considerably with the random seed. We did not attempt larger orders: the sequences of Section [5](05-sequences-of-every-order.md#sec-infinite) make this unnecessary.

The colouring of the $`27\times 27`$ board shown in Figure [2](#fig-27) corresponds to the admissible sequence

<a id="eq-a27"></a>

```math
\begin{aligned} a=(&3,\,21,\,16,\,22,\,2,\,11,\,17,\,8,\,12,\,19,\,1,\,6,\,0,\,13,\\ &26,\,20,\,25,\,7,\,14,\,18,\,9,\,15,\,24,\,4,\,10,\,5,\,23). \end{aligned} \tag{2}
```

*Proof of Theorem [1.2](01-introduction.md#thm-27).* The sequence [(2)](#eq-a27) is admissible for $`m=9`$: $`a(0)=3`$, $`a(1)=21`$, $`a(i)+a(26-i)=26`$, $`\delta_a`$ is a bijection, $`\sigma_a`$ is injective on $`\{0,\dots,24\}`$ and omits 4 and 21, and $`i_1=21\ge 19`$, $`i_2=22\ge 20`$. Theorem [3.3](03-odd-multiples-of-3.md#thm-construction) gives a 27-colouring, and $`\chi(Q_{27})\ge 27`$. ∎

<a id="fig-27"></a>

<p align="center"><img src="figures/fig-27.svg" width="760" alt="fig-27"></p>

**Figure 2.** A 27-colouring of the $`27\times 27`$ queen graph: the square $`L^{\!*}`$ of Theorem [3.3](03-odd-multiples-of-3.md#thm-construction) for the admissible sequence [(2)](#eq-a27). It coincides with the cyclic Latin square $`L_a`$ except in the twelve cells in dark grey (columns $`8,17,26`$ of rows $`0,1`$ and columns $`0,9,18`$ of rows $`25,26`$). The cells of colour 14, one of the six colours affected by the exchanges, are shaded in light grey: they form a solution of the 27-queens problem. The figure was typeset directly from the sequence [(2)](#eq-a27).

<a id="sec-wider"></a>

## 4.3. A wider class of colourings

Admissible sequences were not guessed: they were read off the output of an exhaustive search in a larger class, which we now describe because it shows that, for small orders, nothing was lost.

For odd $`n`$ and $`1\le t<(n-1)/2`$, let $`\mathcal{C}_t(n)`$ be the set of $`n`$-colourings $`c`$ of $`Q_n`$ with colours in $`\mathbb{Z}_n`$ such that

- $`c(\rho(i,j))=-c(i,j)`$ for every cell $`(i,j)`$ (central symmetry), and
- there is a shift sequence $`a`$ on $`I=\{t,\dots,n-1-t\}`$, with $`a`$, $`\delta_a`$ and $`\sigma_a`$ injective on $`I`$, such that $`c(i,j)=L_a(i,j)`$ for all $`i\in I`$.

No assumption is made on the $`2t`$ remaining rows. (If a colouring whose rows $`t,\dots,n-1-t`$ are cyclic is invariant under the half-turn up to a permutation of the colours, this permutation is necessarily of the form $`k\mapsto\kappa-k`$, and since $`n`$ is odd the colours can be renamed so that $`\kappa=0`$.) The class $`\mathcal{C}_t(n)`$ can be enumerated exactly: the shift sequences are generated by backtracking from the middle row outwards; for each of them every colour has only $`2t`$ free columns, hence at most $`(2t)!`$ ways of being completed in the border rows, and the compatible choices are found by an exact cover search.

<a id="prop-wider"></a>

> **Proposition 4.2** (computer enumeration)**.**
>
> - **(i)** $`\mathcal{C}_1(21)=\mathcal{C}_1(27)=\emptyset`$ and $`\mathcal{C}_2(15)=\emptyset`$.
> - **(ii)** $`|\mathcal{C}_2(21)|=2`$ and $`|\mathcal{C}_2(27)|=176`$. In each of these colourings every border row coincides with a cyclic row except in 3 or 6 cells, so that a shift sequence $`a`$ is defined on all rows. Exactly half of the colourings have $`\delta_a`$ bijective; the others are their mirror images. The shift sequences of the former are precisely the admissible sequences: one for $`n=21`$, and 38 for $`n=27`$.
> - **(iii)** Among the 88 colourings of $`\mathcal{C}_2(27)`$ with $`\delta_a`$ bijective, 38 are the squares $`L^{\!*}`$ of Theorem [3.3](03-odd-multiples-of-3.md#thm-construction); the other 50 are obtained from the same sequences by exchanging rows $`0,1`$ and rows $`n-2,n-1`$ on other sets of columns (namely on $`J_1-1`$ and $`J_2+1`$ in 20 cases, and on six columns in 30 cases).
> - **(iv)** $`|\mathcal{C}_3(27)|=182`$: besides the colourings of $`\mathcal{C}_2(27)`$ there are six others, in which rows 1 and $`n-2`$ are cyclic and each of the rows 0, 2, $`n-3`$, $`n-1`$ differs from a cyclic row in twelve cells.

These statements are the outcome of the enumeration ($`5\,198\,988`$ shift sequences for $`\mathcal{C}_2(27)`$, eight seconds of computation). In this sense admissible sequences describe exactly, for $`n=21`$ and $`n=27`$ and up to reflection, the shift sequences of the centrally symmetric colourings with $`n-4`$ cyclic rows; and two border rows on each side are necessary.

<a id="sec-method"></a>

## 4.4. Remarks on the discovery process

The $`27\times 27`$ board had resisted the symmetric stable-set enumeration of \[[21](references.md#ref-Vasquez2006)\]: a run of a program of this type restricted to centrally symmetric colourings explored about half of its top-level subproblems in some $`2\,200`$ hours of CPU time without going beyond 25 pairwise disjoint colour classes. The path to the present construction was experimental. Imposing, in addition to central symmetry, invariance under the translation of Remark [3.8](03-odd-multiples-of-3.md#rem-sym) produced two 21-colourings, and in one of them 17 of the 21 rows were cyclic shifts of one another. This suggested the classes $`\mathcal{C}_t(n)`$; the enumeration of $`\mathcal{C}_2(27)`$ returned a first 27-colouring in $`0.07`$ second. Conditions (A1)–(A4) were then extracted from the 176 colourings of $`\mathcal{C}_2(27)`$, and Theorem [3.3](03-odd-multiples-of-3.md#thm-construction) was proved afterwards. The regular sequences of Section [5](05-sequences-of-every-order.md#sec-infinite) were found in the same way: a search for a simple law modulo 13 among the admissible sequences of order 39 enumerated in Section [4.1](#sec-enum) revealed one sequence of the second kind described in Remark [5.2](05-sequences-of-every-order.md#rem-slopes), the analysis of that remark pointed to the slope −2, and a satisfiability solver was then asked for sequences of this form with a periodic pattern. For even orders, this law was transposed to bands, and a satisfiability solver was asked whether suitable bands of this form exist; the criterion of Lemma [7.1](07-suitable-bands.md#lem-suitable) was read off the sets of direct-free colours of the bands that it returned. The treatment of the multiples of 3 in Section [5.3](05-sequences-of-every-order.md#sec-nine) came next: the coordinate in which their constraints are local was noticed when the collision conditions were written out for the powers of 3, for which a direct search with the solver had failed at order 2187. The two kinds of bands of Section [7](07-suitable-bands.md#sec-evenfam) came last. The first bands, of slope 2 modulo the odd part of $`n`$ with two offsets, only gave the orders $`2m`$ with $`m\equiv 1\pmod{12}`$ and part of the orders divisible by 4; the slope $`1/3`$ and the six offsets were found by trying other slopes, moduli and sets of offsets on the smallest orders that resisted, and Proposition [7.2](07-suitable-bands.md#prop-six) by looking for an invariant that explains the zeros of Table [4](06-even-orders.md#tab-even). The colourings of the multiples of 6 came after that. A search with two border rows on each side had given a 36-colouring and nothing for $`n=42`$; a parity argument (Remark [6.6](06-even-orders.md#rem-parity)) showed that the symmetry which this search imposed on the border rows cannot hold when $`n/2`$ is odd, the same search without this symmetry found colourings for $`n=42`$ and $`n=48`$, and the common shape of the border rows of these three colourings led to Proposition [6.5](06-even-orders.md#prop-tworows). The families of Section [8](08-multiples-of-6.md#sec-sixfam) came last. Periodic motifs drawn at random had been tried first, and no seam had been found for any of them. The logs of the exact cover search of Section [6.3](06-even-orders.md#sec-36) then showed that its successful runs were short ones; with frequent restarts this search became much faster, and it became possible to look for the motif and for the seam at the same time. A first map with an invariant middle was obtained in this way for $`t=59`$, and the insertion of periods was tried on it before Theorem [8.6](08-multiples-of-6.md#thm-pumpsix) was stated. The coordinates of Section [8.1](08-multiples-of-6.md#sec-sixcoord) were written down afterwards, in order to treat the orders with $`3\mid t`$ in the same way.

The programs used in this work, the analysis of their output that led to conditions (A1)–(A4), to Proposition [6.3](06-even-orders.md#prop-even), to the regular sequences of Section [5](05-sequences-of-every-order.md#sec-infinite), to the regular bands of Section [7](07-suitable-bands.md#sec-evenfam) and to the maps of Section [8](08-multiples-of-6.md#sec-sixfam), and first versions of the proofs were produced with the assistance of a generative AI system (Claude, developed by Anthropic; the latest sessions used the model Claude Fable 5.2), used interactively through its command-line programming tool. The proofs written in this text have not been checked line by line by the human authors. What has been checked by machine is the Lean formalisation described at the end of the introduction, which was written with the same system. Independently of any proof, every colouring announced in this paper was expanded into an $`n\times n`$ array and verified by a separate program that knows nothing of the constructions and tests all pairs of cells lying in a common row, column, diagonal or antidiagonal.
