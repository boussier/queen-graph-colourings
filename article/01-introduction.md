# 1. Introduction

The *queen graph* $`Q_n`$ has the $`n^2`$ cells of an $`n\times n`$ chessboard as vertices; two cells are adjacent when a chess queen standing on one of them attacks the other, that is, when they lie in a common row, column or diagonal. Each row is a clique, so $`\chi(Q_n)\ge n`$, and the basic question about the chromatic number of these graphs is:

> *for which $`n`$ does $`\chi(Q_n)=n`$ hold?*

A colouring of $`Q_n`$ with $`n`$ colours, an *$`n`$-colouring* for short, is a partition of the board into $`n`$ solutions of the $`n`$-queens problem; equivalently, it is a Latin square of order $`n`$ in which no symbol occurs twice on a diagonal of the board, whatever the length and the direction of this diagonal. We refer to the survey of Bell and Stevens \[[1](references.md#ref-BellStevens2009)\] for the $`n`$-queens problem and its many variants; Latin squares with closely related properties have been studied under the name of *queen squares* in connection with three-dimensional queens problems \[[2](references.md#ref-McCarty1978), [3](references.md#ref-GarnerHerzberg1981), [4](references.md#ref-Kunt2023)\].

**Background.** When $`\gcd(n,6)=1`$ the cyclic Latin square $`(i,j)\mapsto j-2i \bmod n`$ is an $`n`$-colouring of $`Q_n`$. This is an old observation: Ahrens \[[5](references.md#ref-Ahrens1918), p. 351\] already notes that $`n`$ solutions of the $`n`$-queens problem can then be placed simultaneously on the board, and Pólya \[[6](references.md#ref-Polya1918)\] characterised the “doubly periodic” solutions on which the construction rests; in terms of colourings it appears in Iyer and Menon \[[7](references.md#ref-IyerMenon1966)\] and in Gardner \[[8](references.md#ref-Gardner1969), p. 191\]. If the diagonals are allowed to wrap around the board, the condition $`\gcd(n,6)=1`$ is also necessary \[[6](references.md#ref-Polya1918), [9](references.md#ref-Chandra1974), [10](references.md#ref-Klove1977), [11](references.md#ref-Shapiro1978), [12](references.md#ref-HwangLih1983)\]; in the language of design theory, Knut Vik designs of order $`n`$ exist exactly for these $`n`$ \[[13](references.md#ref-Hedayat1977)\]. Restricting a cyclic colouring of a slightly larger board shows that $`\chi(Q_n)\le n+3`$ for every $`n\ge 5`$ \[[14](references.md#ref-CardosoCostaDuarte2020)\]. On the ordinary board the condition is necessary for $`n\le 10`$: one has $`\chi(Q_n)=4,5,5,7`$ for $`n=2,3,4,6`$ and $`\chi(Q_n)=n+1`$ for $`n=8,9,10`$, the case $`n=8`$ being classical \[[15](references.md#ref-Bennett1910), [16](references.md#ref-Gosset1914)\] and the cases $`n=9,10`$ having been settled by computer \[[17](references.md#ref-MehrotraTrick1996), [18](references.md#ref-Vasquez2004), [19](references.md#ref-ChvatalWeb)\]. It is, however, not necessary in general. The first $`n`$-colourings for orders divisible by 2 or 3 were found in 2003 by Vasquez \[[18](references.md#ref-Vasquez2004)\] for $`n=12`$ and $`n=14`$, and independently by Stertenbrink (see \[[19](references.md#ref-ChvatalWeb)\]). Using an exact enumeration of stable sets under symmetry hypotheses, Vasquez \[[20](references.md#ref-VasquezHabet2004), [21](references.md#ref-Vasquez2006)\] then obtained $`n`$-colourings for

<a id="eq-known"></a>

```math
n\in\{12,14,15,16,18,20,21,22,24,26,28,32\}, \tag{1}
```

and proved the following product theorem, which extends a classical composition of $`n`$-queens solutions \[[22](references.md#ref-AbramsonYung1986), [23](references.md#ref-AbramsonYung1989)\].

<a id="thm-product"></a>

> **Theorem 1.1** (Vasquez \[[21](references.md#ref-Vasquez2006)\])**.** If $`\chi(Q_n)=n`$ and $`\gcd(p,6)=1`$, then $`\chi(Q_{np})=np`$.

The order $`n=30`$ was added by Vasquez and Vimont \[[24](references.md#ref-VasquezVimont2018)\], who extended the same approach. To the best of our knowledge, the orders divisible by 2 or 3 for which $`\chi(Q_n)=n`$ had been established are exactly those obtained from [(1)](#eq-known) and from $`n=30`$ by Theorem [1.1](#thm-product).

Until December 2026 the smallest order left undecided was $`n=27`$. It is singled out at the end of the note \[[21](references.md#ref-Vasquez2006)\] (“we do not know, for instance, the chromatic number of the graph corresponding to the board of dimension $`n=27`$”); it is Problem 1 on Chvátal's web page on queen graphs \[[19](references.md#ref-ChvatalWeb)\], it was the first open case of the corresponding entries of the On-Line Encyclopedia of Integer Sequences \[[25](references.md#ref-OEIS-A088202)\], and it is recalled as such in recent work \[[26](references.md#ref-AragonArtachoCampoyElser2020), [4](references.md#ref-Kunt2023)\]. Queen graphs are also standard benchmarks for graph colouring algorithms, from the DIMACS challenge \[[27](references.md#ref-JohnsonTrick1996)\] to recent work on exact methods and satisfiability encodings \[[17](references.md#ref-MehrotraTrick1996), [28](references.md#ref-GualandiMalucelli2012), [29](references.md#ref-HeuleKarahaliosVanHoeve2022), [30](references.md#ref-Knuth4B), [31](references.md#ref-SubercaseauxPrzybockiHeule2026)\]; these general-purpose methods are currently limited to much smaller orders.

**Independent work.** On 16 December 2026, Pereira, Sá Neves, Przybocki, Battleman and Heule \[[32](references.md#ref-PereiraEtAl2026)\] made public a Lean 4 formalisation of a proof that $`\chi(Q_n)=n`$ for every $`n\ge 11`$. Their result was public before ours, and we make no claim of priority. The work reported here was done independently, without knowledge of theirs: according to our own records, the case $`n=27`$ and all orders $`n\ge 11`$ that are not multiples of 12 were obtained and formalised by 19 November 2026 (and pushed to a private repository on 20 November), and the multiples of 12 by 7 December 2026. The two proofs are different. Theirs reduces the theorem, through Theorem [1.1](#thm-product), to five infinite families of explicit colourings and to 154 orders treated one by one. Ours describes every colouring by one shift per row together with a fixed repair of the border rows, obtains each family by inserting periods into a few permutations found by computer, and also covers the seven exceptional orders $`n\le 10`$. Wherever this text says that an order was “open”, “undecided” or “new”, this refers to the literature that existed when the work was done.

**Results.** The main result of this paper is that $`\chi(Q_n)=n`$ for every $`n\ge 11`$ (Theorem [1.12](#thm-main)). We state our results in the order in which they are proved. The first one settles the case $`n=27`$.

<a id="thm-27"></a>

> **Theorem 1.2.** $`\chi(Q_{27})=27`$.

A 27-colouring is displayed in Figure [2](04-admissible-sequences.md#fig-27). It is not an isolated object: it is an instance of a construction that applies to every board whose order is an odd multiple of 3, provided that a certain permutation exists. Say that a Latin square is *cyclic* if each of its rows is obtained from the row $`0,1,\dots,n-1`$ by a cyclic shift. A cyclic Latin square can be an $`n`$-colouring of $`Q_n`$ only if $`\gcd(n,6)=1`$ (Lemma [2.2](02-preliminaries.md#lem-cyclic)). We show that, for $`n=3m`$ with $`m`$ odd, a permutation $`a`$ of $`\mathbb{Z}_n`$ satisfying four arithmetic conditions — an *admissible sequence*, Definition [3.1](03-odd-multiples-of-3.md#def-admissible) — gives rise to an $`n`$-colouring of $`Q_n`$ that differs from the cyclic Latin square with shifts $`a(0),\dots,a(n-1)`$ in twelve cells only, located in the first two and the last two rows (Theorem [3.3](03-odd-multiples-of-3.md#thm-construction)). The proof is elementary. Our main result determines the orders for which admissible sequences exist.

<a id="thm-infinite"></a>

> **Theorem 1.3.** Let $`m\ge 3`$ be an odd integer. There exists an admissible sequence of order $`3m`$ if and only if $`m\ge 7`$.

For $`m\in\{3,5\}`$ the non-existence is elementary (Proposition [4.1](04-admissible-sequences.md#prop-small)). For $`m\ge 7`$ the sequences are explicit. Modulo $`m`$ they are linear up to a bounded perturbation, and their admissibility can then be read off a pattern on which all constraints are local; when this pattern is periodic away from the first and the last rows of the board, periods can be inserted, which increases $`m`$ by 18 when $`m`$ is coprime to 3 and by 12 when $`m`$ is a multiple of 3 (Theorems [5.6](05-sequences-of-every-order.md#thm-pump) and [5.10](05-sequences-of-every-order.md#thm-pumpnine)). Eight sequences found by computer, of orders between 99 and 183, suffice to reach all but seventeen values of $`m`$; for these, which satisfy $`m\le 43`$, admissible sequences were found by direct search (Section [4](04-admissible-sequences.md#sec-search)). Together with the cyclic colourings and with the order 15 of [(1)](#eq-known), Theorem [1.3](#thm-infinite) settles the question for all odd orders:

<a id="cor-odd"></a>

> **Corollary 1.4.** $`\chi(Q_n)=n`$ for every odd integer $`n\ge 5`$ other than $`n=9`$.

Recall that $`\chi(Q_3)=5`$ and $`\chi(Q_9)=10`$. To our knowledge, the only orders divisible by 3 for which the equality was known are those of the families $`\{n_0p:\gcd(p,6)=1\}`$ given by Theorem [1.1](#thm-product).

For even orders an even simpler pattern works: all rows except the first and the last one are rows of a cyclic Latin square, and the two remaining rows are determined by an explicit rule (Proposition [6.3](06-even-orders.md#prop-even)). Such a colouring is determined by the shifts of the rows $`1,\dots,n-2`$, which form what we call a *band*.

<a id="thm-even"></a>

> **Theorem 1.5.** For every even integer $`n\ge 20`$ that is not divisible by 3, there exists an $`n`$-colouring of $`Q_n`$ of the form described in Proposition [6.3](06-even-orders.md#prop-even).

The proof follows the same lines as that of Theorem [1.3](#thm-infinite). The bands to which Proposition [6.3](06-even-orders.md#prop-even) applies are characterised by the position of four of their rows (Lemma [7.1](07-suitable-bands.md#lem-suitable)). When 4 divides $`n`$ we use bands that are linear of slope $`1/3`$ modulo $`n/2`$ up to a bounded perturbation, and otherwise bands of slope 2 modulo $`n/2`$; in both cases periods can be inserted, which increases $`n`$ by 24 (Theorems [7.6](07-suitable-bands.md#thm-pumpfour) and [7.10](07-suitable-bands.md#thm-pumptwo)). Eight bands found by computer, of orders between 76 and 182, suffice to reach all but 34 orders; for these, which satisfy $`n\le158`$, bands were found by direct search (Section [6.2](06-even-orders.md#sec-evenexist)). Together with Corollary [1.4](#cor-odd) and with the orders $`n\in\{14,16\}`$ of [(1)](#eq-known), Theorem [1.5](#thm-even) gives:

<a id="cor-all"></a>

> **Corollary 1.6.** $`\chi(Q_n)=n`$ for every integer $`n\ge 11`$ that is not a multiple of 6.

Hence, among the integers that are not multiples of 6, the equality $`\chi(Q_n)=n`$ fails exactly for $`n\in\{2,3,4,8,9,10\}`$. Corollary [1.6](#cor-all) answers, outside the multiples of 6, the second problem on Chvátal's page \[[19](references.md#ref-ChvatalWeb)\]: *is $`Q_n`$ $`n`$-colourable for all sufficiently large $`n`$?* For the multiples of 6 the situation is different.

<a id="thm-six"></a>

> **Theorem 1.7.** Let $`n`$ be a multiple of 6.
>
> - **(a)** There is no $`n`$-colouring of $`Q_n`$ whose rows $`1,\dots,n-2`$ are rows of a cyclic Latin square; in particular there is none of the form described in Proposition [6.3](06-even-orders.md#prop-even).
> - **(b)** If $`36\le n\le576`$, then $`\chi(Q_n)=n`$.

Assertion (a) follows from an examination of the four corners of the board and from a computation of sums of squares modulo $`2n`$ (Proposition [7.2](07-suitable-bands.md#prop-six)). For (b) we use colourings with two non-cyclic rows on each side of the board: the four border rows are explicit, and the cyclic rows in between are given by a permutation that satisfies a few conditions (Proposition [6.5](06-even-orders.md#prop-tworows)). Such permutations were found by computer for each of the 20 multiples of 6 from 36 to 150 and for 162, 168, 174, 186, 192, 216, 222, 246, 258, 282, 288, 318, 324, 384, 432, 486 ([Appendix C](appendix-c-maps-for-multiples-of-6.md#app-36)), and for 354, 366, 378, 390, 402, 414, 426, 438, 462, 474, 498, 510, 534, 546, 576 ([Appendix F](appendix-f-base-maps-for-multiples-of-6.md#app-sixbases)); for 156, 180, 198, 204, 210, 228, 234, 240, 252, 264, 270, 276, 294, 300, 306, 312, 330, 336, 342, 348, 360, 372, 396, 408, 420, 444, 450, 456, 468, 480, 492, 504, 516, 522, 528, 540, 552, 558, 564, 570 we use Theorem [1.1](#thm-product). Together with Corollary [1.6](#cor-all) and with the orders 12, 18, 24 and 30 of \[[21](references.md#ref-Vasquez2006), [24](references.md#ref-VasquezVimont2018)\], this gives:

<a id="cor-range"></a>

> **Corollary 1.8.** $`\chi(Q_n)=n`$ for every integer $`n`$ such that $`11\le n\le581`$.

Up to 200, these colourings cover 85 orders that were open in the literature cited above; the precise list is given in Section [9](09-summary-and-open-problems.md#sec-summary). For $`n=24`$ and $`n=30`$ no permutation satisfies the hypotheses of Proposition [6.5](06-even-orders.md#prop-tworows).

The permutations found by computer are far from arbitrary: with $`t=n/6`$, the quantity $`a(i)+2i`$ takes few values modulo $`t`$. When $`t`$ is odd we found permutations in which this structure is, moreover, periodic away from the border rows, and periods can be inserted as for the orders that are not multiples of 6.

<a id="thm-sixodd"></a>

> **Theorem 1.9.** $`\chi(Q_{6t})=6t`$ for every odd integer $`t\ge 3`$. In other words, $`\chi(Q_n)=n`$ for every $`n\equiv 6\pmod{12}`$ with $`n\ge 18`$.

<a id="cor-twelve"></a>

> **Corollary 1.10.** $`\chi(Q_n)=n`$ for every integer $`n\ge 11`$ that is not a multiple of 12.

Thus, among the integers that are not multiples of 12, the equality $`\chi(Q_n)=n`$ fails exactly for $`n\in\{2,3,4,6,8,9,10\}`$.

The proof of Theorem [1.9](#thm-sixodd) (Section [8](08-multiples-of-6.md#sec-sixfam)) rests on coordinates in which the hypotheses of Proposition [6.5](06-even-orders.md#prop-tworows) no longer depend on $`t`$, on a statement on the insertion of periods (Theorem [8.6](08-multiples-of-6.md#thm-pumpsix)) and on 14 permutations found by computer: one for each of the twelve classes of integers coprime to 6 modulo 36, and one for each of the classes of 3 and 9 modulo 12.

Theorem [8.6](08-multiples-of-6.md#thm-pumpsix) also applies when $`t`$ is even; an insertion of periods then increases $`n`$ by 72. The permutations it requires are much harder to find in this case. We found 4 of them, of orders 576, 600, 612 and 624, which cover the residues 0, 2, 3 and 4 of $`t/2`$ modulo 6; the two other residues are those of the integers coprime to 6, for which Theorem [1.1](#thm-product) applies to the order 12.

<a id="thm-sixeven"></a>

> **Theorem 1.11.** $`\chi(Q_{6t})=6t`$ for every even integer $`t\ge 2`$. In other words, $`\chi(Q_n)=n`$ for every multiple $`n`$ of 12.

Together with Corollary [1.10](#cor-twelve) and with the values of $`\chi(Q_n)`$ for $`n\le 10`$ recalled above, Theorem [1.11](#thm-sixeven) determines the integers $`n`$ such that $`\chi(Q_n)=n`$.

<a id="thm-main"></a>

> **Theorem 1.12.** Let $`n`$ be a positive integer. Then $`\chi(Q_n)=n`$ if and only if $`n\notin\{2,3,4,6,8,9,10\}`$.

In particular $`Q_n`$ is $`n`$-colourable for every $`n\ge 11`$, which answers the second problem of \[[19](references.md#ref-ChvatalWeb)\]; this is also the theorem of \[[32](references.md#ref-PereiraEtAl2026)\].

**Method and organisation.** The colourings of the small orders that enter the proofs of Theorems [1.3](#thm-infinite) and [1.5](#thm-even), and those of the multiples of 6, were found by computer, but none of them needs a computer to be trusted in principle: each is described by a sequence of about $`n/2`$ integers ([Appendix A](appendix-a-sequences-of-small-order.md#app-odd), [Appendix B](appendix-b-bands-for-even-orders.md#app-even) and [Appendix C](appendix-c-maps-for-multiples-of-6.md#app-36)), and its validity follows from Theorem [3.3](03-odd-multiples-of-3.md#thm-construction), from Proposition [6.3](06-even-orders.md#prop-even) or from Proposition [6.5](06-even-orders.md#prop-tworows) once a few conditions on this sequence have been checked. In addition, every colouring was expanded and verified cell by cell by an independent program. For the other orders, the proof of Theorem [1.3](#thm-infinite) combines two statements on the insertion of periods, which are proved by hand, with eight sequences found with a satisfiability solver ([Appendix D](appendix-d-base-sequences.md#app-bases)); here the computer is only needed to check that these eight sequences satisfy the hypotheses of those statements. The proof of Theorem [1.5](#thm-even) has the same structure, with eight bands ([Appendix E](appendix-e-base-bands.md#app-evenbases)), and so have the proofs of Theorems [1.9](#thm-sixodd) and [1.11](#thm-sixeven), with 14 and 4 maps respectively ([Appendix F](appendix-f-base-maps-for-multiples-of-6.md#app-sixbases)).

**Formal verification.** Theorem [1.12](#thm-main) has been formalised in Lean 4 with Mathlib (folder `lean/` of the repository that contains this text). The statement `chromatic_number_queen_graph` says that the chromatic number of the queen graph on $`n\times n`$ cells, as defined in Mathlib, is equal to $`n`$ if and only if $`n`$ is none of 2, 3, 4, 6, 8, 9, 10. The formalisation follows the plan of this text: Theorem [1.3](#thm-infinite) (`theorem_T_iff`), Theorem [1.5](#thm-even) (`theorem_P`), Theorem [1.9](#thm-sixodd) (`theorem_E`), Theorem [1.11](#thm-sixeven) (`theorem_F`), the statements on the insertion of periods, Theorem [1.1](#thm-product), and, for the seven exceptional orders, an exhaustive search checked by the kernel. It uses neither `sorry` nor `native_decide`, and it depends only on the axioms `propext`, `Classical.choice` and `Quot.sound`. Lean checks the statements and its own proofs of them. It does not check the proofs written in this text, which follow the same plan but have not been compared with the formal ones line by line.

Section [2](02-preliminaries.md#sec-prelim) fixes the notation and recalls the facts we need about cyclic Latin squares. Section [3](03-odd-multiples-of-3.md#sec-odd) contains the construction for odd multiples of 3 and its proof. Section [4](04-admissible-sequences.md#sec-search) is devoted to admissible sequences: non-existence for $`m\le 5`$, exhaustive enumeration for $`m\le 13`$, local search for larger $`m`$, and a completeness check showing that for $`n=21`$ and $`n=27`$ they account for all colourings of a natural wider class. Section [5](05-sequences-of-every-order.md#sec-infinite) introduces regular sequences and proves Theorem [1.3](#thm-infinite) and Corollary [1.4](#cor-odd). Section [6](06-even-orders.md#sec-even) introduces bands for even orders and treats the small orders and the multiples of 6, Section [7](07-suitable-bands.md#sec-evenfam) proves Theorems [1.5](#thm-even) and [1.7](#thm-six) and Corollaries [1.6](#cor-all) and [1.8](#cor-range), Section [8](08-multiples-of-6.md#sec-sixfam) proves Theorems [1.9](#thm-sixodd), [1.11](#thm-sixeven) and [1.12](#thm-main) and Corollary [1.10](#cor-twelve), and Section [9](09-summary-and-open-problems.md#sec-summary) summarises the status of the orders $`n\le 200`$ and states an open problem.
