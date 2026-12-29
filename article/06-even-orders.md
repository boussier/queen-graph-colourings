<a id="sec-even"></a>

# 6. Even orders

In this section $`n=2h`$ is even. One border row at the top and one at the bottom now suffice when $`3\nmid n`$ and $`n\ge 20`$ (Theorem [1.5](01-introduction.md#thm-even)); they never do when 3 divides $`n`$ (Proposition [7.2](07-suitable-bands.md#prop-six)), and for the multiples of 6 we use two border rows on each side (Section [6.3](#sec-36)).

## 6.1. Bands

<a id="def-band"></a>

> **Definition 6.1.** A *band* of order $`n`$ is a map $`b\colon\{1,\dots,n-2\}\to\mathbb{Z}_n`$ such that
>
> - **(B1)** $`b(n-1-i)=n-2-b(i)`$ for $`1\le i\le n-2`$;
> - **(B2)** $`b`$, $`\delta_b\colon i\mapsto b(i)-i`$ and $`\sigma_b\colon i\mapsto b(i)+i`$ are injective on $`\{1,\dots,n-2\}`$.

By Lemma [2.1](02-preliminaries.md#lem-band), the rows $`1,\dots,n-2`$ of the cyclic square $`L_b`$ contain no pair of attacking cells with the same colour. A band has $`n-2`$ rows; this is the largest possible number when $`n`$ is divisible by 3 or by 4, since at most $`n-2`$ queens can then be placed on the $`n\times n`$ torus without attacking each other \[[38](references.md#ref-Monsky1989), [39](references.md#ref-Heden1992)\].

<a id="lem-missing"></a>

> **Lemma 6.2.** A band $`b`$ takes every value of $`\mathbb{Z}_n`$ except $`h-1`$ and $`n-1`$. Consequently, in rows $`1,\dots,n-2`$ of $`L_b`$, colour $`k`$ occupies every column except $`\langle k-1\rangle`$ and $`\langle k+h-1\rangle`$.

*Proof.* The involution $`v\mapsto n-2-v`$ of $`\mathbb{Z}_n`$ has exactly two fixed points, $`h-1`$ and $`n-1`$. Since $`n`$ is even, rows $`i`$ and $`n-1-i`$ are distinct, so $`b(i)\ne b(n-1-i)=n-2-b(i)`$ by (B2), and $`b(i)`$ is not a fixed point. As $`b`$ is injective on $`n-2`$ rows, it takes all other values. The second assertion follows because colour $`k`$ lies in row $`i`$ at column $`\langle b(i)+k\rangle`$. ∎

Thus every colour has exactly two cells left to occupy, one in row 0 and one in row $`n-1`$, and two columns to do so. For a colour $`k`$ there are two possibilities, which we call the *direct* and the *crossed* placement:

```math
\begin{aligned} D_k&=\{(0,\langle k-1\rangle),\,(n-1,\langle k+h-1\rangle)\}, \\ X_k&=\{(0,\langle k+h-1\rangle),\,(n-1,\langle k-1\rangle)\}. \end{aligned}
```

Colours $`k`$ and $`k+h`$ have the same two free columns; they can be completed simultaneously only if both take the direct placement or both take the crossed one. We therefore work with the classes of colours modulo $`h`$. We say that colour $`k`$ is *direct-free* if neither cell of $`D_k`$ lies on a diagonal or an antidiagonal through a cell of colour $`k`$ in rows $`1,\dots,n-2`$ of $`L_b`$, and that a class $`t\in\mathbb{Z}_h`$ is direct-free if both colours of this class are.

<a id="prop-even"></a>

> **Proposition 6.3.** Let $`n=2h`$ be even and let $`b`$ be a band of order $`n`$. Suppose that $`T\subseteq\mathbb{Z}_h`$ is a set of direct-free classes containing at least one element of $`\{t,1-t\}`$ for every $`t\in\mathbb{Z}_h`$, and exactly one when $`t\ne 1-t`$. Define $`c`$ on the $`n\times n`$ board by $`c(i,j)=L_b(i,j)`$ for $`1\le i\le n-2`$ and, for $`0\le j\le n-1`$,
>
> ```math
> \begin{aligned} c(0,j)&=\begin{cases} j+1 & \text{if } (j+1 \bmod h)\in T, \\ j+1+h & \text{otherwise,}\end{cases} \\ [1ex] c(n-1,j)&=\begin{cases} j+1+h & \text{if } (j+1 \bmod h)\in T, \\ j+1 & \text{otherwise.}\end{cases} \end{aligned}
> ```
>
> Then $`c`$ is an $`n`$-colouring of $`Q_n`$.

In other words, the colours whose class belongs to $`T`$ take the direct placement and the others take the crossed one. When $`h`$ is even the involution $`t\mapsto 1-t`$ of $`\mathbb{Z}_h`$ has no fixed point; when $`h`$ is odd it has exactly one, $`t_0=(h+1)/2`$, and the hypothesis requires $`t_0\in T`$.

*Proof.* By construction every colour $`k`$ occupies $`D_k`$ or $`X_k`$ in rows 0 and $`n-1`$, according to whether its class is in $`T`$ or not, and two colours of the same class make the same choice. Hence each cell of rows 0 and $`n-1`$ receives exactly one colour, each colour occurs once in every row and, by Lemma [6.2](#lem-missing), once in every column. It remains to consider diagonals and antidiagonals within a colour class.

Two cells in rows $`1,\dots,n-2`$ are handled by Lemma [2.1](02-preliminaries.md#lem-band). The two cells of $`D_k`$, or of $`X_k`$, lie $`n-1`$ rows and $`h\ne n-1`$ columns apart. A cell of $`D_k`$ and a cell of colour $`k`$ in rows $`1,\dots,n-2`$ do not attack each other when $`k`$ is direct-free, which is the case for every colour whose class is in $`T`$.

Finally let $`k`$ be a colour whose class $`t`$ is not in $`T`$. Then $`1-t\in T`$, so the colour $`1-k`$ is direct-free. By (B1),

```math
L_b(\rho(i,j))=(n-1-j)-b(n-1-i)=(n-1-j)-(n-2-b(i))=1-L_b(i,j)
```

for $`1\le i\le n-2`$, so the half-turn maps the cells of colour $`1-k`$ in rows $`1,\dots,n-2`$ onto those of colour $`k`$. It maps $`D_{1-k}=\{(0,\langle -k\rangle),(n-1,\langle h-k\rangle)\}`$ onto $`\{(n-1,\langle k-1\rangle),(0,\langle k+h-1\rangle)\}=X_k`$. As $`\rho`$ preserves the attack relation and $`1-k`$ is direct-free, no cell of $`X_k`$ attacks a cell of colour $`k`$ in rows $`1,\dots,n-2`$. ∎

The colouring of Proposition [6.3](#prop-even) satisfies $`c(i,\langle j+h\rangle)=c(i,j)+h`$ on the whole board, and $`c(\rho(i,j))=1-c(i,j)`$ in rows $`1,\dots,n-2`$; when $`h`$ is even the latter identity also holds in the two border rows, and when $`h`$ is odd it holds there except on the four cells occupied by the two colours of the class $`t_0`$. The two border rows are again made of pieces of cyclic rows: on the columns $`j`$ with $`(j+1\bmod h)\in T`$, rows 0 and $`n-1`$ are the cyclic rows of shifts $`n-1`$ and $`h-1`$, the two values missed by the band, and on the other columns these two shifts are exchanged.

<a id="sec-evenexist"></a>

## 6.2. Existence of suitable bands

Given a band, the hypothesis of Proposition [6.3](#prop-even) is tested in time $`O(n^2)`$, and the choice of $`T`$ is then immediate: from each orbit $`\{t,1-t\}`$ one takes a direct-free class. We enumerated all bands for $`n\le 30`$ (Table [4](#tab-even)).

<a id="tab-even"></a>

**Table 4.** Number of bands of order $`n`$ and number of those satisfying the hypothesis of Proposition [6.3](#prop-even) (exhaustive enumeration).

| $`n`$ | bands | suitable | $`n`$ | bands | suitable |
|--:|--:|--:|--:|--:|--:|
| 8 | 4 | 0 | 20 | $`1\,408`$ | 16 |
| 10 | 8 | 0 | 22 | $`5\,248`$ | 12 |
| 12 | 8 | 0 | 24 | $`26\,240`$ | 0 |
| 14 | 64 | 0 | 26 | $`71\,296`$ | 708 |
| 16 | 144 | 0 | 28 | $`381\,504`$ | $`4\,116`$ |
| 18 | 608 | 0 | 30 | $`402\,848`$ | 0 |

So $`n=20`$ is the smallest order to which Proposition [6.3](#prop-even) applies, and it applies to $`20,22,26,28`$ but to none of $`12,18,24,30`$. As a check of the proposition itself, for these four orders the colouring was built and verified for every suitable band and every admissible choice of $`T`$, that is, 32, 12, $`2\,256`$ and $`13\,616`$ colourings respectively. For larger orders, bands were produced by the local search of Section [4.2](04-admissible-sequences.md#sec-ls), the cost being the number of coincidences among the values of $`b`$, $`\delta_b`$ and $`\sigma_b`$ and the moves preserving (B1); each band found is tested, and if it is not suitable the search resumes after a few random transpositions.

<a id="prop-evensmall"></a>

> **Proposition 6.4** (computer verification)**.** For each of the 34 orders $`n`$ listed in [Appendix B](appendix-b-bands-for-even-orders.md#app-even), the band $`b`$ given there satisfies the hypothesis of Proposition [6.3](#prop-even), with $`T`$ formed, for each orbit $`\{t,1-t\}`$, of the smaller representative if it is direct-free and of the other one otherwise.

These 34 orders are the even integers $`n\ge 20`$ not divisible by 3 that are not reached by the constructions of Section [7](07-suitable-bands.md#sec-evenfam); the largest one is 158. The local search found a suitable band after examining between 2 and about $`1\,300`$ bands. On one core of the server mentioned above, a successful run took less than half a minute for $`n\le 46`$, between one second and four minutes for $`50\le n\le 68`$, and between twenty seconds and twenty-five minutes for $`70\le n\le 116`$; for the larger orders most runs did not succeed within this time. With eight runs of two hours for each order, a suitable band was found for $`n=118`$ and $`n=124`$, but not for the other even orders $`n`$ not divisible by 3 with $`118<n\le 194`$; the bands of [Appendix B](appendix-b-bands-for-even-orders.md#app-even) for the orders 122, 130, 134, 142, 146, 154, 158 were obtained afterwards with a satisfiability solver, among bands that are linear up to a bounded perturbation (Section [7.5](07-suitable-bands.md#sec-remarks7)). For the multiples of 6 the search was unsuccessful: no suitable band exists for $`n\in\{12,18,24,30\}`$ (Table [4](#tab-even)), and for $`n=36`$, 42, 48, 54 and 60 none was found among the $`47\,343`$, $`19\,827`$, $`1\,896`$, $`3\,679`$ and $`1\,428`$ bands produced in five minutes of computation each. The reason is given by Proposition [7.2](07-suitable-bands.md#prop-six) below: there is no suitable band at all when $`n`$ is a multiple of 6.

<a id="sec-36"></a>

## 6.3. Multiples of 6: two border rows

When $`n`$ is a multiple of 6, one border row on each side is not enough (Proposition [7.2](07-suitable-bands.md#prop-six)), and we use two. In this subsection $`n=6t`$ with $`t\ge 4`$, so that $`h=3t`$. The columns are divided into six *blocks* of $`t`$ consecutive columns, the column $`j`$ belonging to the block $`\lfloor j/t\rfloor`$. Let $`a\colon\{2,\dots,n-3\}\to\mathbb{Z}_n`$ be a map such that

- **(S1)** $`a(n-1-i)=n-2-a(i)`$ for $`2\le i\le n-3`$;
- **(S2)** $`a`$, $`\delta_a`$ and $`\sigma_a`$ are injective on $`\{2,\dots,n-3\}`$.

We define $`c`$ on the $`n\times n`$ board by $`c(i,j)=j-a(i)`$ for $`2\le i\le n-3`$ and, in the four border rows $`r\in\{0,1,n-2,n-1\}`$, by

<a id="eq-border"></a>

```math
c(r,j)=j-e_r\bigl(\lfloor j/t\rfloor\bigr), \tag{11}
```

where the *offsets* $`e_r(0),\dots,e_r(5)`$ of the six blocks are

<a id="eq-offsets"></a>

```math
\begin{aligned} e_0&=(3t-1,\ 5t-1,\ 3t-1,\ 5t-1,\ 3t-1,\ 5t-1),\\ e_1&=(5t-1,\ t-1,\ 5t-1,\ t-1,\ -1,\ -1),\\ e_{n-2}&=(-1,\ -1,\ -1,\ -1,\ 5t-1,\ t-1),\\ e_{n-1}&=(t-1,\ 3t-1,\ t-1,\ 3t-1,\ t-1,\ 3t-1). \end{aligned} \tag{12}
```

<a id="prop-tworows"></a>

> **Proposition 6.5.** Let $`n=6t`$ with $`t\ge 4`$, and let $`a`$ satisfy (S1) and (S2). Suppose that
>
> - **(T1)** $`a`$ omits the values $`t-1`$, $`3t-1`$, $`5t-1`$ and $`6t-1`$;
> - **(T2)** $`\delta_a`$ omits $`t+1`$, $`3t-1`$, $`3t`$ and $`5t-2`$, and $`\sigma_a`$ omits 0, $`t-2`$, $`5t-1`$ and $`6t-3`$;
> - **(T3)** the rows $`i_1,\dots,i_6`$ such that
>
>   $`\displaystyle \begin{aligned} \sigma_a(i_1)&=3t-1, & \delta_a(i_2)&=5t-1, & \sigma_a(i_3)&=5t, \\ \delta_a(i_4)&=t-2, & \sigma_a(i_5)&=t, & \delta_a(i_6)&=-2 \end{aligned}`$
>
>   satisfy $`i_1\ge 5t`$, $`i_2\ge 5t`$, $`i_3\ge 3t+1`$, $`i_4\ge 5t+1`$, $`i_5\ge 4t+1`$ and $`i_6\ge 4t+1`$.
>
> Then $`c`$ is an $`n`$-colouring of $`Q_n`$.

By (S2), each of $`a`$, $`\delta_a`$, $`\sigma_a`$ omits exactly four elements of $`\mathbb{Z}_n`$; thus (T1) and (T2) give all the omitted values, and the rows $`i_1,\dots,i_6`$ exist and are unique.

*Proof.* All offsets are congruent to −1 modulo $`t`$: $`e_r(m)=\varepsilon_r(m)\,t-1`$ with $`\varepsilon_r(m)\in\{1,3,5,6\}`$. Let $`B_\mu=\{\mu t+1,\dots,\mu t+t\}`$, $`\mu\in\mathbb{Z}_6`$, be the six *colour blocks*. By [(11)](#eq-border), in row $`r`$ the block $`m`$ of columns receives the colours of $`B_{m-\varepsilon_r(m)}`$, in increasing order. One checks on [(12)](#eq-offsets) that, for each of the four border rows, $`m\mapsto m-\varepsilon_r(m)`$ is a bijection of $`\mathbb{Z}_6`$: its values for $`m=0,\dots,5`$ are $`(3,2,5,4,1,0)`$, $`(1,0,3,2,4,5)`$, $`(0,1,2,3,5,4)`$ and $`(5,4,1,0,3,2)`$ for $`r=0,1,n-2,n-1`$ respectively. Hence every border row contains every colour once. The same table shows that a given colour block $`B_\mu`$ meets the four values $`\varepsilon=1,3,5,6`$ once each in the four border rows; for instance $`B_0`$ lies in the blocks 5, 1, 0, 3 of the rows 0, 1, $`n-2`$, $`n-1`$, with $`\varepsilon=5,1,6,3`$. So a colour $`k`$ occupies in the border rows the four columns $`\langle k+e\rangle`$, $`e\in\{t-1,3t-1,5t-1,6t-1\}`$; by (T1) and (S2) these are exactly the columns that it does not occupy in the rows $`2,\dots,n-3`$. Thus every colour occurs once in every row and once in every column, and it remains to consider diagonals and antidiagonals.

Two cells of the rows $`2,\dots,n-3`$ are handled by Lemma [2.1](02-preliminaries.md#lem-band). Two cells of the same colour in two border rows have columns that differ, modulo $`n`$, by the difference of two distinct offsets, that is, by a non-zero multiple of $`t`$; their distance is therefore one of $`t,2t,3t,4t,5t`$, whereas the distance between two border rows is 1, $`6t-3`$, $`6t-2`$ or $`6t-1`$, none of which is a multiple of $`t`$ because $`t\ge 4`$.

Finally let $`(r,x)`$ be a cell of a border row, with offset $`e`$ and colour $`k=x-e`$, and let $`i`$ be a row of $`\{2,\dots,n-3\}`$, in which the colour $`k`$ lies in the column $`p=\langle a(i)+k\rangle`$. The two cells lie on a common diagonal when $`p=x+i-r`$, and on a common antidiagonal when $`p=x-i+r`$. Since $`p\equiv a(i)+x-e \pmod n`$, the first equation holds modulo $`n`$ exactly when $`\delta_a(i)=e-r`$, and the second one exactly when $`\sigma_a(i)=e+r`$; if the congruence holds, the equation itself holds if and only if its right-hand side lies in $`\{0,\dots,n-1\}`$. As $`r\equiv 0,1,-2,-1`$ for the four border rows, the two cells attack each other exactly in the following cases:

| row | diagonal | antidiagonal |
|:--|:--|:--|
| $`r=0`$ | $`\delta_a(i)=e`$ and $`x\le n-1-i`$ | $`\sigma_a(i)=e`$ and $`x\ge i`$ |
| $`r=1`$ | $`\delta_a(i)=e-1`$ and $`x\le n-i`$ | $`\sigma_a(i)=e+1`$ and $`x\ge i-1`$ |
| $`r=n-2`$ | $`\delta_a(i)=e+2`$ and $`x\ge n-2-i`$ | $`\sigma_a(i)=e-2`$ and $`x\le i+1`$ |
| $`r=n-1`$ | $`\delta_a(i)=e+1`$ and $`x\ge n-1-i`$ | $`\sigma_a(i)=e-1`$ and $`x\le i`$ |

By (S1), $`\delta_a(n-1-i)=-1-\delta_a(i)`$ and $`\sigma_a(n-1-i)=-3-\sigma_a(i)`$, so that the rows at which $`\delta_a`$ takes the values $`t`$, 1, $`5t+1`$ are $`n-1-i_2`$, $`n-1-i_6`$, $`n-1-i_4`$, and the rows at which $`\sigma_a`$ takes the values $`3t-2`$, $`5t-3`$, $`t-3`$ are $`n-1-i_1`$, $`n-1-i_5`$, $`n-1-i_3`$. We go through the four border rows, using (T2) and (T3).

*Row 0.* For $`e=3t-1`$ (blocks $`0,2,4`$, so that $`x\le 5t-1`$): $`\delta_a`$ omits $`3t-1`$, and $`\sigma_a=3t-1`$ at $`i_1\ge 5t>x`$. For $`e=5t-1`$ (blocks $`1,3,5`$, so that $`x\ge t`$): $`\sigma_a`$ omits $`5t-1`$, and $`\delta_a=5t-1`$ at $`i_2`$, with $`n-1-i_2\le t-1<x`$.

*Row 1.* For $`e=5t-1`$ (blocks $`0,2`$, $`x\le 3t-1`$): $`\delta_a`$ omits $`5t-2`$, and $`\sigma_a=5t`$ at $`i_3`$, with $`i_3-1\ge 3t>x`$. For $`e=t-1`$ (blocks $`1,3`$, $`t\le x\le 4t-1`$): $`\delta_a=t-2`$ at $`i_4`$, with $`n-i_4\le t-1<x`$, and $`\sigma_a=t`$ at $`i_5`$, with $`i_5-1\ge 4t>x`$. For $`e=-1`$ (blocks $`4,5`$, $`x\ge 4t`$): $`\sigma_a`$ omits 0, and $`\delta_a=-2`$ at $`i_6`$, with $`n-i_6\le 2t-1<x`$.

*Row $`n-2`$.* For $`e=-1`$ (blocks 0 to 3, $`x\le 4t-1`$): $`\sigma_a`$ omits −3, and $`\delta_a=1`$ at $`i=n-1-i_6`$, with $`n-2-i=i_6-1\ge 4t>x`$. For $`e=5t-1`$ (block 4, $`4t\le x\le 5t-1`$): $`\delta_a=5t+1`$ at $`i=n-1-i_4`$, with $`n-2-i=i_4-1\ge 5t>x`$, and $`\sigma_a=5t-3`$ at $`i=n-1-i_5`$, with $`i+1\le 2t-1<x`$. For $`e=t-1`$ (block 5, $`x\ge 5t`$): $`\delta_a`$ omits $`t+1`$, and $`\sigma_a=t-3`$ at $`i=n-1-i_3`$, with $`i+1\le 3t-1<x`$.

*Row $`n-1`$.* For $`e=t-1`$ (blocks $`0,2,4`$, $`x\le 5t-1`$): $`\sigma_a`$ omits $`t-2`$, and $`\delta_a=t`$ at $`i=n-1-i_2`$, with $`n-1-i=i_2\ge 5t>x`$. For $`e=3t-1`$ (blocks $`1,3,5`$, $`x\ge t`$): $`\delta_a`$ omits $`3t`$, and $`\sigma_a=3t-2`$ at $`i=n-1-i_1`$, with $`i\le t-1<x`$.

In each case the inequality that an attack would require fails. ∎

The hypotheses of Proposition [6.5](#prop-tworows) are also necessary: we checked by computer, for every multiple $`n`$ of 6 with $`24\le n\le 150`$, that under (S1) and (S2) the map $`c`$ defined by [(11)](#eq-border) and [(12)](#eq-offsets) is an $`n`$-colouring only if (T1)–(T3) hold.

The colouring $`c`$ satisfies $`c\circ\rho=1-c`$ in the rows $`2,\dots,n-3`$, by (S1), and in the rows 0 and $`n-1`$, but not in the rows 1 and $`n-2`$. When $`t`$ is odd this cannot be avoided.

<a id="rem-parity"></a>

> **Remark 6.6.** Let $`n=2h`$ with $`h`$ odd, let $`T\ge 1`$, and let $`c`$ be an $`n`$-colouring of $`Q_n`$ such that $`c(i,j)=j-a(i)`$ for $`T\le i\le n-1-T`$, where $`a(n-1-i)=n-2-a(i)`$. Then the identity $`c\circ\rho=1-c`$ fails in the border rows. Indeed, as $`c`$ is a colouring, $`a`$ and $`\delta_a`$ are injective on the rows $`T,\dots,n-1-T`$. Let $`O`$ be the set of the $`2T`$ values omitted by $`a`$, and call $`x-c(r,x)`$ the *offset* of a cell $`(r,x)`$ of a border row; it belongs to $`O`$, and each colour meets each element of $`O`$ once in the border rows.
>
> The sum of the elements of $`\mathbb{Z}_n`$ is $`h`$, so the values of $`a`$ sum to $`h-\sum O`$. The rows $`T,\dots,n-1-T`$ form $`h-T`$ pairs $`\{i,n-1-i\}`$ and sum to $`h+T`$. The set of the values of $`\delta_a`$ is invariant under $`v\mapsto -1-v`$, which has no fixed point; hence the $`2T`$ values omitted by $`\delta_a`$ form $`T`$ pairs of sum −1, and the values of $`\delta_a`$ sum to $`h+T`$. Since $`\sum\delta_a(i)=\sum a(i)-\sum i`$, we get $`\sum O=h-2T`$. Now $`O`$ is invariant under $`e\mapsto -2-e`$, whose fixed points are −1 and $`h-1`$; it consists of pairs $`\{w,-2-w\}`$, of sum −2, and of fixed points, and the value of $`\sum O`$ shows that $`O`$ is made of −1, $`h-1`$ and $`T-1`$ pairs $`\{w,-2-w\}`$.
>
> In a border row the offsets sum to 0 in $`\mathbb{Z}_n`$, because the columns and the colours both run over $`\mathbb{Z}_n`$; as $`n`$ is even, the number of cells of this row with an odd offset is even. Suppose now that $`c\circ\rho=1-c`$. Then the half-turn maps a cell of offset $`e`$ in row $`r`$ to a cell of offset $`-2-e`$ in row $`n-1-r`$, so that, in the rows $`0,\dots,T-1`$, the offset −1 occurs $`h`$ times, and the two offsets of a pair $`\{w,-2-w\}`$, which have the same parity, occur $`n`$ times altogether. As $`h-1`$ is even, the number of cells of these $`T`$ rows with an odd offset is congruent to $`h`$ modulo 2, hence odd: a contradiction.

For $`h`$ odd the colourings of Proposition [6.3](#prop-even) are in the same situation: there the symmetry fails on the four cells of the two colours of the class $`t_0`$.

<a id="prop-sixbands"></a>

> **Proposition 6.7** (computer verification)**.** For each of the 36 orders $`n`$ of [Appendix C](appendix-c-maps-for-multiples-of-6.md#app-36), namely the multiples of 6 from 36 to 150 and 162, 168, 174, 186, 192, 216, 222, 246, 258, 282, 288, 318, 324, 384, 432, 486, the map $`a`$ given there satisfies (S1), (S2) and (T1)–(T3).

These maps were found as follows. For even $`n`$ one can look for colourings with $`T`$ border rows on each side exactly as in Section [4.3](04-admissible-sequences.md#sec-wider): the rows $`T,\dots,n-1-T`$ are those of a cyclic square $`L_a`$, where $`a`$ satisfies (S1) and (S2) on these rows and is produced by local search, and the $`2T`$ border rows are found by exact cover. With $`T=2`$ and border rows subject to $`c\circ\rho=1-c`$, this search produced a first 36-colouring of $`Q_{36}`$ after about $`5\times 10^4`$ maps $`a`$; it examined $`8.5\times 10^6`$, $`3.7\times 10^6`$ and $`1.7\times 10^6`$ maps for $`n=42`$, 48 and 54 respectively without finding a colouring, and for 42 and 54 it could not find any, by Remark [6.6](#rem-parity). Without the symmetry of the border rows, the same search found 42-colourings after $`15\,637`$ and $`132\,927`$ maps, for two different seeds, and a 48-colouring after $`747\,886`$ maps. In all these colourings, as in the first 36-colouring, the values omitted by $`a`$ are congruent to −1 modulo $`t`$, and each border row consists of at most six intervals of columns on which $`j-c(r,j)`$ is constant. In the 48-colouring these intervals are unions of blocks, and its border rows are those of [(12)](#eq-offsets); Proposition [6.5](#prop-tworows) was obtained by writing down, for this border, the conditions under which no cell of a border row is attacked.

Under (S1) and (S2), conditions (T1)–(T3) only forbid some of the values of each $`a(i)`$, and the local search can take them into account directly: it then looks for the map $`a`$ alone, and the border rows need not be searched any more. For each order from 36 to 96, and for $`n=120`$, a run on one core succeeded in less than a minute, although runs with other seeds took several minutes; for the other orders from 102 to 132 the fastest of five to sixteen runs with different seeds took between 3 and 6 minutes, for $`n=138`$, 144 and 150 between 19 and 24 minutes, and for $`n=162`$ and $`n=174`$ the first run to succeed, among twenty and eleven respectively, took 112 and 72 minutes; for $`n=168`$ and $`n=192`$, among five and twenty-six runs, 99 and 104 minutes. For $`n=186`$, twenty-two runs of two to three hours failed, and one of sixty further runs succeeded after 28 minutes. The maps for the orders from 216 on were found differently: by an exact cover search (dancing links) restricted to the maps such that $`a(i)\equiv -2i+c \pmod{n/6}`$ for every row $`i`$, with $`c`$ in a set of four or seven values; for $`n=216`$, 246 and 258 it took between twelve minutes and an hour on twenty to thirty cores. The running time of one randomised run of this search is heavy-tailed, and successful runs are short: with runs limited to $`50\,000`$ nodes instead of $`10^8`$, the same search takes a few seconds for $`n=222`$ and $`n=282`$ and between one minute and half an hour for $`n=288`$, 318, 324, 384 and 432. The map of order 486 is the first prolongation of the map of order 414 (Section [8](08-multiples-of-6.md#sec-sixfam)).For $`n=24`$ and $`n=30`$ no map satisfies the hypotheses of Proposition [6.5](#prop-tworows), as an exhaustive search shows.
