<a id="sec-odd"></a>

# 3. A near-cyclic construction for odd multiples of 3

Throughout this section $`n=3m`$, where $`m\ge 3`$ is odd. Thus $`n`$ is odd and $`(m-3)/2`$ is an integer.

<a id="def-admissible"></a>

> **Definition 3.1.** A permutation $`a`$ of $`\mathbb{Z}_n`$ is an *admissible sequence* of order $`n`$ if it satisfies the following four conditions.
>
> - **(A1)** $`a(0)=\dfrac{m-3}{2}`$, $`a(1)=a(0)+2m`$, and $`a(n-1-i)=n-1-a(i)`$ for every $`i`$.
> - **(A2)** The map $`\delta_a\colon i\mapsto a(i)-i`$ is a bijection of $`\mathbb{Z}_n`$.
> - **(A3)** The map $`\sigma_a\colon i\mapsto a(i)+i`$ is injective on $`\{0,1,\dots,n-3\}`$, and it takes neither the value $`a(0)+1`$ nor the value $`a(1)`$.
> - **(A4)** Let $`i_1`$ and $`i_2`$ be the rows defined by $`\delta_a(i_1)=a(1)`$ and $`\delta_a(i_2)=a(0)-1`$. Then $`i_1\ge 2m+1`$ and $`i_2\ge 2m+2`$.

Condition (A3) does not ask $`\sigma_a`$ to be injective on all rows, and indeed it cannot be:

<a id="lem-forced"></a>

> **Lemma 3.2.** If $`a`$ satisfies (A1), then $`a(n-2)=a(0)+2`$ and $`a(n-1)=a(1)+2`$. Equivalently,
>
> ```math
> \sigma_a(n-2)=\sigma_a(0)=a(0)\qquad\text{and}\qquad \sigma_a(n-1)=\sigma_a(1)=a(1)+1 .
> ```

*Proof.* By (A1), $`a(0)+a(1)=2a(0)+2m=3m-3\equiv -3 \pmod n`$. Hence $`a(n-2)=n-1-a(1)\equiv a(0)+2`$ and $`a(n-1)=n-1-a(0)\equiv a(1)+2`$. ∎

Thus (A3) states that the two coincidences of Lemma [3.2](#lem-forced) are the only ones, and it prescribes the two values that $`\sigma_a`$ consequently omits. An admissible sequence is in particular an orthomorphism of $`\mathbb{Z}_n`$ for which $`\sigma_a`$ is as close to a bijection as (A1) permits.

<a id="thm-construction"></a>

> **Theorem 3.3.** Let $`n=3m`$ with $`m\ge 3`$ odd, and let $`a`$ be an admissible sequence of order $`n`$. Let $`L=L_a`$ be the cyclic Latin square $`L(i,j)=j-a(i)`$, and let $`L^{\!*}`$ be obtained from $`L`$ by the following two exchanges:
>
> - for every $`j\in J_1=\{m-1,\,2m-1,\,3m-1\}`$, exchange the entries $`L(0,j)`$ and $`L(1,j)`$;
> - for every $`j\in J_2=\{0,\,m,\,2m\}`$, exchange the entries $`L(n-2,j)`$ and $`L(n-1,j)`$.
>
> Then $`L^{\!*}`$ is an $`n`$-colouring of the queen graph $`Q_n`$. In particular $`\chi(Q_n)=n`$.

The remainder of this section is devoted to the proof. We fix an admissible sequence $`a`$ and write $`p_k(i)=\langle a(i)+k\rangle`$ for the column of colour $`k`$ in row $`i`$ of $`L`$.

<a id="lem-four"></a>

> **Lemma 3.4.** $`L`$ is a Latin square, and the pairs of attacking cells of $`L`$ that carry the same colour are exactly the four pairs
>
> ```math
> \begin{aligned} &\{(0,n-2),\,(n-2,0)\}, & &\{(0,n-1),\,(n-2,1)\}, \\ &\{(1,n-2),\,(n-1,0)\}, & &\{(1,n-1),\,(n-1,1)\}. \end{aligned}
> ```

*Proof.* Every row of $`L`$ contains every colour once, and so does every column because $`a`$ is a permutation. Consider two cells of colour $`k`$ in rows $`i<i'`$. As in the proof of Lemma [2.1](02-preliminaries.md#lem-band), they cannot lie on a common diagonal by (A2), and if they lie on a common antidiagonal then $`\sigma_a(i)=\sigma_a(i')`$, which by (A3) and Lemma [3.2](#lem-forced) forces $`(i,i')=(0,n-2)`$ or $`(i,i')=(1,n-1)`$.

Let $`(i,i')=(0,n-2)`$. By Lemma [3.2](#lem-forced), $`p_k(n-2)=\langle p_k(0)+2\rangle`$. The two cells lie on a common antidiagonal if and only if $`p_k(0)-p_k(n-2)=n-2`$, which happens exactly when $`p_k(0)\in\{n-2,n-1\}`$ and then $`p_k(n-2)=p_k(0)+2-n\in\{0,1\}`$. This gives the first two pairs. The case $`(i,i')=(1,n-1)`$ is identical and gives the last two. ∎

So the cyclic square $`L`$ fails to be a colouring only because of four pairs of cells, located in two opposite corners of the board (Figure [1](#fig-21)). The exchanges of Theorem [3.3](#thm-construction) repair these four conflicts; the point of the proof is that they do not create new ones.

Let $`H=\{0,m,2m\}`$ be the subgroup of order 3 of $`\mathbb{Z}_n`$, so that $`J_1=-1+H`$ and $`J_2=H`$, and put

```math
\begin{aligned} K_1&=\{L(0,j): j\in J_1\}=-a(0)-1+H, \\ K_2&=\{L(n-2,j): j\in J_2\}=-a(0)-2+H, \end{aligned}
```

where the second expression of $`K_2`$ uses $`a(n-2)=a(0)+2`$.

<a id="lem-latin"></a>

> **Lemma 3.5.**
>
> - **(i)** $`\{L(1,j): j\in J_1\}=K_1`$ and $`\{L(n-1,j): j\in J_2\}=K_2`$. Consequently $`L^{\!*}`$ is a Latin square.
> - **(ii)** $`K_1\cap K_2=\emptyset`$ and $`K_2=-K_1`$.
> - **(iii)** Each of the four pairs of Lemma [3.4](#lem-four) has its colour in $`K_1\cup K_2`$.
> - **(iv)** A colour $`k\in K_1`$ occupies in $`L^{\!*}`$ the cells $`(0,y)`$ and $`(1,x)`$, where $`x=p_k(0)`$ and $`y=p_k(1)=\langle x-m\rangle`$ are two distinct elements of $`J_1`$, and the cells $`(i,p_k(i))`$ for $`2\le i\le n-1`$.

*Proof.* (i) Since $`a(1)=a(0)+2m`$, we have $`L(1,j)=L(0,j)-2m=L(0,j)+m`$ for every $`j`$; as $`K_1`$ is a coset of $`H`$, adding $`m`$ maps it onto itself. Likewise, by Lemma [3.2](#lem-forced), $`a(n-1)-a(n-2)=a(1)-a(0)=2m`$, so that $`L(n-1,j)=L(n-2,j)+m`$ and $`\{L(n-1,j):j\in J_2\}=K_2+m=K_2`$. Therefore each exchange replaces, in each of the two rows concerned, a set of three entries by the same set of entries in a different order; rows keep their content, and so do columns, since exchanged entries stay in their column.

(ii) $`K_1`$ and $`K_2`$ are the cosets of $`H`$ containing $`-a(0)-1`$ and $`-a(0)-2`$. These differ by 1, which is not a multiple of $`m`$; hence the cosets are distinct, that is, disjoint. Moreover $`-K_1=a(0)+1+H`$, and $`a(0)+1\equiv -a(0)-2 \pmod m`$ because $`2a(0)+3=m`$.

(iii) The cells $`(0,n-1)`$ and $`(1,n-1)`$ lie in column $`n-1=3m-1\in J_1`$ and in rows 0 and 1, so their colours belong to $`K_1`$ by (i). The cells $`(n-2,0)`$ and $`(n-1,0)`$ lie in column $`0\in J_2`$, so their colours belong to $`K_2`$.

(iv) Let $`k\in K_1`$. By definition of $`K_1`$, $`x=p_k(0)\in J_1`$, and $`y=p_k(1)=\langle x+2m\rangle=\langle x-m\rangle\in J_1`$ with $`y\ne x`$. In $`L`$, colour $`k`$ lies at $`(0,x)`$ and $`(1,y)`$; after the first exchange the entry $`L(1,y)=k`$ has moved to $`(0,y)`$ and the entry $`L(0,x)=k`$ to $`(1,x)`$. By (ii), $`k\notin K_2`$, so the second exchange does not move colour $`k`$. ∎

<a id="lem-K1"></a>

> **Lemma 3.6.** For $`k\in K_1`$, no two cells of colour $`k`$ in $`L^{\!*}`$ attack each other.

*Proof.* We use the description of Lemma [3.5](#lem-latin)(iv). Since $`L^{\!*}`$ is a Latin square, only diagonals and antidiagonals have to be examined.

*The cells $`(0,y)`$ and $`(1,x)`$.* They lie in consecutive rows and $`|x-y|\in\{m,2m\}`$, which is different from 1.

*Two cells in rows $`i,i'\ge 2`$.* These cells have the same positions as in $`L`$, and by Lemma [3.4](#lem-four) every attacking pair of $`L`$ with a common colour meets row 0 or row 1.

*The cell $`(0,y)`$ and a cell $`(i,p_k(i))`$ with $`i\ge 2`$.* If they lie on a common diagonal, then $`p_k(i)-y=i`$, hence $`a(i)-a(1)\equiv i`$, that is, $`\delta_a(i)=a(1)`$ and $`i=i_1`$. But then $`p_k(i_1)=y+i_1\ge (m-1)+(2m+1)=n`$ by (A4), which is impossible. If they lie on a common antidiagonal, then $`y-p_k(i)=i`$, hence $`\sigma_a(i)=a(1)`$, a value excluded by (A3).

*The cell $`(1,x)`$ and a cell $`(i,p_k(i))`$ with $`i\ge 2`$.* If they lie on a common diagonal, then $`p_k(i)-x=i-1`$, hence $`\delta_a(i)=a(0)-1`$ and $`i=i_2`$; then $`p_k(i_2)=x+i_2-1\ge (m-1)+(2m+2)-1=n`$ by (A4), which is impossible. If they lie on a common antidiagonal, then $`x-p_k(i)=i-1`$, hence $`\sigma_a(i)=a(0)+1`$, a value excluded by (A3). ∎

<a id="lem-halfturn"></a>

> **Lemma 3.7.** $`L^{\!*}(\rho(i,j))=-L^{\!*}(i,j)`$ for every cell $`(i,j)`$.

*Proof.* By (A1), $`L(\rho(i,j))=(n-1-j)-a(n-1-i)=(n-1-j)-(n-1-a(i))=-L(i,j)`$. The half-turn maps the cells $`(0,j)`$ and $`(1,j)`$, $`j\in J_1`$, to the cells $`(n-1,n-1-j)`$ and $`(n-2,n-1-j)`$, and $`n-1-J_1=J_2`$. Hence $`\rho`$ carries the first exchange of Theorem [3.3](#thm-construction) to the second one, and the identity $`L\circ\rho=-L`$ is inherited by $`L^{\!*}`$. ∎

*Proof of Theorem [3.3](#thm-construction).* By Lemma [3.5](#lem-latin)(i), $`L^{\!*}`$ is a Latin square, so it remains to show that no colour class contains two cells on a common diagonal or antidiagonal. A colour outside $`K_1\cup K_2`$ occupies the same cells in $`L^{\!*}`$ as in $`L`$, and these are pairwise non-attacking by Lemmas [3.4](#lem-four) and [3.5](#lem-latin)(iii). The colours of $`K_1`$ are handled by Lemma [3.6](#lem-K1). Finally, by Lemma [3.7](#lem-halfturn) the class of a colour $`-k`$ in $`L^{\!*}`$ is the image under the half-turn $`\rho`$ of the class of $`k`$; since $`\rho`$ preserves the attack relation and $`K_2=-K_1`$ by Lemma [3.5](#lem-latin)(ii), the colours of $`K_2`$ are settled as well. ∎

<a id="rem-sym"></a>

> **Remark 3.8** (Symmetries)**.** Besides the half-turn symmetry of Lemma [3.7](#lem-halfturn), $`L^{\!*}`$ satisfies $`L^{\!*}(i,\langle j+m\rangle)=L^{\!*}(i,j)+m`$ for all $`(i,j)`$: this holds for every cyclic square, and $`J_1`$ and $`J_2`$ are invariant under translation by $`m`$. The colour classes of $`k`$, $`k+m`$ and $`k+2m`$ are therefore cyclic translates of one another, and the class of colour 0 is invariant under the half-turn. Central symmetry is the hypothesis under which the order 15 was treated in \[[21](references.md#ref-Vasquez2006)\].

<a id="rem-cond"></a>

> **Remark 3.9** (On the conditions)**.** The values imposed by (A1) are not arbitrary. For the exchange in rows $`0,1`$ to preserve the Latin property one needs $`a(1)-a(0)\in\{m,2m\}`$; for the conflicts between rows 0 and $`n-2`$ to be confined to the last two columns one needs $`a(n-2)=a(0)+2`$; with the half-turn symmetry and $`a(1)-a(0)=2m`$ this gives $`2a(0)=m-3`$. Reflecting the board in a vertical axis exchanges diagonals and antidiagonals, and yields a mirror version of Theorem [3.3](#thm-construction) in which the roles of $`\delta_a`$ and $`\sigma_a`$ are exchanged. We do not claim that (A1)–(A4) are necessary for a near-cyclic colouring to exist; Section [4.3](04-admissible-sequences.md#sec-wider) shows that they are the only possibility within a natural class when $`n\in\{21,27\}`$.

<a id="ex-21"></a>

> **Example 3.10.** Let $`n=21`$, $`m=7`$. The sequence $`a`$ given in the second row of the following table is admissible.
>
> | $`i`$ | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 | 19 | 20 |
> |:--|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|
> | $`a(i)`$ | 2 | 16 | 13 | 8 | 3 | 14 | 20 | 11 | 5 | 1 | 10 | 19 | 15 | 9 | 0 | 6 | 17 | 12 | 7 | 4 | 18 |
> | $`\delta_a(i)`$ | 2 | 15 | 11 | 5 | 20 | 9 | 14 | 4 | 18 | 13 | 0 | 8 | 3 | 17 | 7 | 12 | 1 | 16 | 10 | 6 | 19 |
> | $`\sigma_a(i)`$ | 2 | 17 | 15 | 11 | 7 | 19 | 5 | 18 | 13 | 10 | 20 | 9 | 6 | 1 | 14 | 0 | 12 | 8 | 4 | 2 | 17 |
>
> Indeed $`a(0)=2=(7-3)/2`$, $`a(1)=16=a(0)+14`$, and $`a(i)+a(20-i)=20`$ for all $`i`$; $`\delta_a`$ is a bijection; $`\sigma_a`$ is injective on $`\{0,\dots,18\}`$ and omits $`3=a(0)+1`$ and $`16=a(1)`$; finally $`i_1=17\ge 15`$ and $`i_2=16\ge 16`$. The square $`L_a`$ and the cells involved in the proof are shown in Figure [1](#fig-21). Here $`K_1=\{4,11,18\}`$ and $`K_2=\{3,10,17\}`$. This is the only admissible sequence of order 21 (Section [4.1](04-admissible-sequences.md#sec-enum)).

<a id="fig-21"></a>

<p align="center"><img src="figures/fig-21.svg" width="640" alt="fig-21"></p>

**Figure 1.** The cyclic Latin square $`L_a`$ for the admissible sequence of order 21 (Example [3.10](#ex-21)); rows are numbered from top to bottom. The eight cells in darker grey form the four conflicting pairs of Lemma [3.4](#lem-four). The twelve shaded cells, in columns $`J_1=\{6,13,20\}`$ of rows $`0,1`$ and in columns $`J_2=\{0,7,14\}`$ of rows $`19,20`$, are those exchanged in Theorem [3.3](#thm-construction); after the two exchanges the square is a 21-colouring of $`Q_{21}`$. The figure was typeset directly from the sequence $`a`$.
