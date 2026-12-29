<a id="sec-sixfam"></a>

# 8. Multiples of 6: insertion of periods

In this section $`n=6t`$ with $`t\ge 7`$, and $`a\colon\{2,\dots,n-3\}\to\mathbb{Z}_n`$ is a map as in Section [6.3](06-even-orders.md#sec-36). We say that $`a`$ is *linear modulo $`t`$&#8203;* if for every row $`i`$

<a id="eq-linmod"></a>

```math
a(i)=-2i+c(i)+t\,J(i)\qquad\text{in }\mathbb{Z}_n, \tag{24}
```

where the *offset* $`c(i)`$ is an integer of the set $`C=\{-5,-3,-1,1\}`$ if $`t`$ is odd, of $`C=\{-5,-4,\dots,1\}`$ if $`t`$ is even, and the *level* $`J(i)`$ is an element of $`\mathbb{Z}_6`$. As $`t\ge 7`$, the offset and the level of a row are determined by $`a(i)`$. The maps of [Appendix C](appendix-c-maps-for-multiples-of-6.md#app-36) from the order 216 on were found in this class (Section [6.3](06-even-orders.md#sec-36)). For $`\mu\in\{1,2,3\}`$ we put

```math
v_\mu(i)=-\mu\,i+c(i)+t\,J(i),\qquad\text{so that } v_2=a,\quad v_3=\delta_a,\quad v_1=\sigma_a.
```

<a id="sec-sixcoord"></a>

## 8.1. Coordinates

Let $`t'=t`$ if $`t`$ is odd and $`t'=t/2`$ if $`t`$ is even; let $`\omega=t/t'`$ and $`M=18\,\omega`$, so that $`t'M=18t=3n`$. A pair $`(z,\lambda)\in\mathbb{Z}\times\mathbb{Z}_M`$ is a *site* of the row $`i`$ if

<a id="eq-site"></a>

```math
3i\equiv z+t'\lambda \pmod{18t}. \tag{25}
```

This makes sense: $`3i`$ is defined modulo $`3n=18t`$, and so is $`t'\lambda`$ because $`t'M=18t`$. The sites of a row are deduced from one another by $`(z,\lambda)\mapsto(z+kt',\lambda-k)`$, $`k\in\mathbb{Z}`$; exactly one of them satisfies $`0\le z<t'`$, and we call it the *fundamental site* of the row. The sites of all the rows of the board are the elements of

```math
R=\{(z,\lambda)\in\mathbb{Z}\times\mathbb{Z}_M \;:\; z+t'\lambda\equiv 0 \pmod 3\},
```

a set that only depends on the parity of $`t`$ and on the residue of $`t'`$ modulo 3. The border rows 0, 1, $`n-2`$ and $`n-1`$ have the sites $`(0,0)`$, $`(3,0)`$, $`(-6,0)`$ and $`(-3,0)`$.

<a id="lem-sixcoll"></a>

> **Lemma 8.1.** Let $`i`$ and $`i'`$ be two rows, with sites $`(z,\lambda)`$ and $`(z',\lambda')`$, offsets $`c`$, $`c'`$ and levels $`J`$, $`J'`$, and put $`\Delta z=z'-z`$, $`\Delta c=c'-c`$, $`\Delta\lambda=\lambda'-\lambda`$ and $`\Delta J=J'-J`$. For $`\mu\in\{1,2,3\}`$,
>
> ```math
> v_\mu(i)=v_\mu(i')\iff (3\Delta c-\mu\Delta z)+t'\,(3\omega\Delta J-\mu\Delta\lambda)\equiv 0 \pmod{18t}.
> ```

*Proof.* In $`\mathbb{Z}_{6t}`$ we have $`v_\mu(i')-v_\mu(i)=-\mu(i'-i)+\Delta c+t\Delta J`$, and an element $`x`$ of $`\mathbb{Z}_{6t}`$ is zero if and only if $`3x`$ is zero in $`\mathbb{Z}_{18t}`$. By [(25)](#eq-site), $`3(i'-i)\equiv\Delta z+t'\Delta\lambda`$, and $`3t=3\omega t'`$. ∎

<a id="lem-sixlocal"></a>

> **Lemma 8.2** (Collisions are local)**.** Two distinct rows $`i`$, $`i'`$ satisfy $`v_\mu(i)=v_\mu(i')`$ if and only if they have sites $`(z,\lambda)`$, $`(z',\lambda')`$ such that
>
> <a id="eq-sixrule"></a>
>
> ```math
> \mu\,\Delta z=3\,\Delta c\qquad\text{and}\qquad \mu\,\Delta\lambda\equiv 3\omega\,\Delta J \pmod M . \tag{26}
> ```
>
> For such sites $`|\Delta z|\le 18`$.

*Proof.* If [(26)](#eq-sixrule) holds, then $`v_\mu(i)=v_\mu(i')`$ by Lemma [8.1](#lem-sixcoll). Conversely, let $`(z,\lambda)`$, $`(z',\lambda')`$ be any sites of two rows such that $`v_\mu(i)=v_\mu(i')`$. By Lemma [8.1](#lem-sixcoll), $`3\Delta c-\mu\Delta z`$ is a multiple of $`t'`$, say $`kt'`$, and then $`k\equiv\mu\Delta\lambda-3\omega\Delta J\pmod M`$. We claim that $`\mu`$ divides $`k`$. This is clear for $`\mu=1`$. For $`\mu=3`$ we have $`k\equiv 3(\Delta\lambda-\omega\Delta J)\pmod M`$, and 3 divides $`M`$. For $`\mu=2`$ and $`t`$ even, $`k\equiv 2\Delta\lambda-6\Delta J\pmod{36}`$ is even. For $`\mu=2`$ and $`t`$ odd, $`kt=3\Delta c-2\Delta z`$ is even, because the offsets are odd; as $`t`$ is odd, $`k`$ is even. Replacing the site $`(z',\lambda')`$ by $`(z'+(k/\mu)t',\,\lambda'-k/\mu)`$ we obtain $`3\Delta c-\mu\Delta z=0`$, and the congruence on the levels follows from Lemma [8.1](#lem-sixcoll). Finally $`|\Delta z|=3|\Delta c|/\mu\le 18`$, since the offsets lie between −5 and 1. ∎

Explicitly, $`a(i)=a(i')`$ if and only if $`2\Delta z=3\Delta c`$ and $`2\Delta\lambda\equiv 3\Delta J\pmod{18}`$ (for $`t`$ odd) or $`\Delta\lambda\equiv 3\Delta J\pmod{18}`$ (for $`t`$ even); $`\delta_a(i)=\delta_a(i')`$ if and only if $`\Delta z=\Delta c`$ and $`\Delta\lambda\equiv\Delta J\pmod 6`$, respectively $`\Delta\lambda\equiv 2\Delta J\pmod{12}`$; and $`\sigma_a(i)=\sigma_a(i')`$ if and only if $`\Delta z=3\Delta c`$ and $`\Delta\lambda\equiv 3\Delta J\pmod{18}`$, respectively $`\Delta\lambda\equiv 6\Delta J\pmod{36}`$. The integer $`t`$ does not appear in these conditions.

<a id="lem-sixspecial"></a>

> **Lemma 8.3.** Let $`e\in\mathbb{Z}_6`$ and let $`f`$ be an integer; if $`\mu=2`$ and $`t`$ is odd, suppose that $`c-f`$ is even. A row with offset $`c`$ and level $`J`$ satisfies $`v_\mu(i)=et+f`$ if and only if it has a site $`(z,\lambda)`$ such that
>
> ```math
> \mu\,z=3\,(c-f)\qquad\text{and}\qquad \mu\,\lambda\equiv 3\omega\,(J-e) \pmod M .
> ```

*Proof.* As in the two preceding proofs, with $`3\bigl(v_\mu(i)-et-f\bigr)\equiv\bigl(3(c-f)-\mu z\bigr)+t'\bigl(3\omega(J-e)-\mu\lambda\bigr)\pmod{18t}`$. ∎

The values that occur in (T1), (T2) and (T3) are all of the form $`et+f`$: for (T1), $`\mu=2`$ and $`(e,f)=(1,-1)`$, $`(3,-1)`$, $`(5,-1)`$, $`(6,-1)`$; for (T2), $`\mu=3`$ and $`(e,f)=(1,1)`$, $`(3,-1)`$, $`(3,0)`$, $`(5,-2)`$, or $`\mu=1`$ and $`(e,f)=(0,0)`$, $`(1,-2)`$, $`(5,-1)`$, $`(6,-3)`$; for (T3), $`\mu=1`$ and $`(e,f)=(3,-1)`$, $`(5,0)`$, $`(1,0)`$, or $`\mu=3`$ and $`(e,f)=(5,-1)`$, $`(1,-2)`$, $`(0,-2)`$. By Lemma [8.3](#lem-sixspecial), a row that takes one of these values has a site $`(z,\lambda)`$ with $`z=3(c+1)/2`$, $`z=c-f`$ or $`z=3(c-f)`$, hence with

<a id="eq-sixwindow"></a>

```math
-15\le z\le 12 . \tag{27}
```

<a id="lem-sixrows"></a>

> **Lemma 8.4.** Let $`(z,\lambda)`$ be the fundamental site of the row $`i`$, with $`0\le i<n`$ and $`0\le\lambda<M`$. Then $`\lfloor i/t\rfloor=\lfloor\lambda/(3\omega)\rfloor`$, and $`i`$ is a multiple of $`t`$ if and only if $`z=0`$ and $`3\omega`$ divides $`\lambda`$. Moreover $`(-3-z,\,-\lambda)`$ is a site of the row $`n-1-i`$, and (S1) holds if and only if $`c(n-1-i)=-4-c(i)`$ and $`J(n-1-i)=-J(i)`$ for every row $`i`$.

*Proof.* We have $`3i=z+t'\lambda`$ as integers, so $`i/t=(\lambda+z/t')/(3\omega)`$ with $`0\le z/t'<1`$. Next, $`3(n-1-i)\equiv -3-z-t'\lambda\pmod{18t}`$. Finally $`a(n-1-i)+2(n-1-i)=c(n-1-i)+tJ(n-1-i)`$ and $`n-2-a(i)+2(n-1-i)=-4-c(i)-tJ(i)`$ in $`\mathbb{Z}_n`$, and an element of $`\mathbb{Z}_n`$ has at most one expression $`c+tJ`$ with $`c\in C`$, a set which is invariant under $`c\mapsto -4-c`$. ∎

<a id="sec-sixpump"></a>

## 8.2. Seams, motifs and the insertion of periods

We fix the parity of $`t`$ and the residue of $`t'`$ modulo 3, hence the set $`R`$, and an integer $`A\ge 13`$.

<a id="def-seam"></a>

> **Definition 8.5.** A *seam* is a map $`\Sigma`$ which gives an offset and a level to each site $`(z,\lambda)\in R`$ with $`-(A+2)\le z\le A-1`$, except the four sites of the border rows. A *motif* is a map $`\Phi\colon R\to C\times\mathbb{Z}_6`$ which is *invariant under a translation* $`(Z_0,L_0,J_0)`$, that is,
>
> ```math
> \Phi(z+Z_0,\lambda+L_0)=\Phi(z,\lambda)+(0,J_0)\qquad\text{for all }(z,\lambda)\in R,
> ```
>
> where $`Z_0>0`$ and $`Z_0+t'L_0\equiv 0\pmod 3`$. For $`t'\ge 2A+3`$ we denote by $`a[\Sigma,\Phi;t]`$ the map that is linear modulo $`t`$ and gives to the row of fundamental site $`(z,\lambda)`$ the offset and the level
>
> ```math
> \Sigma(z,\lambda)\ \text{ if } z<A,\qquad \Sigma(z-t',\lambda+1)\ \text{ if } z>t'-3-A,\qquad \Phi(z,\lambda)\ \text{ otherwise.}
> ```
>
> The rows of the third kind form the *middle* of the map, of *length* $`t'-2-2A`$.

In terms of rows, the translation is $`i\mapsto i+P`$ with $`P=(Z_0+t'L_0)/3`$, and the invariance of the motif reads $`a(i+P)=a(i)-2P+tJ_0`$. By [(27)](#eq-sixwindow), all the rows that occur in (T1)–(T3) have a site in the domain of the seam.

<a id="thm-pumpsix"></a>

> **Theorem 8.6** (Insertion of periods, orders $`6t`$)**.** Let $`\Sigma`$ be a seam, let $`\Phi`$ be a motif invariant under the translation $`(Z_0,L_0,J_0)`$, and let $`T`$ be a positive integer such that $`Z_0`$ and 3 divide $`T`$, $`(T/Z_0)L_0\equiv 0\pmod M`$ and $`(T/Z_0)J_0\equiv 0\pmod 6`$. Let $`t_1`$ be such that the middle of $`a_1=a[\Sigma,\Phi;t_1]`$ has length at least $`18+Z_0`$. If $`a_1`$ satisfies (S1), (S2) and (T1)–(T3), then so does $`a[\Sigma,\Phi;t]`$ for every $`t`$ of the same parity as $`t_1`$ such that $`t'=t_1'+sT`$ with $`s\ge 0`$. Consequently $`\chi(Q_{6t})=6t`$ for all these $`t`$.

*Proof.* Let $`a=a[\Sigma,\Phi;t]`$, $`B=t'-3-A`$ and $`B_1=t_1'-3-A`$, so that the middle of $`a_1`$ has length $`L_1=B_1-A+1\ge 18+Z_0`$.

*Two charts.* Every row of the board of order $`6t`$ has exactly one site $`(\zeta,\lambda)`$ with $`-(A+2)\le\zeta\le B`$; by definition it receives $`\Sigma(\zeta,\lambda)`$ if $`\zeta<A`$ and $`\Phi(\zeta,\lambda)`$ if $`\zeta\ge A`$. Hence, on the sites with $`-(A+2)\le\zeta\le B_1`$, the maps $`a`$ and $`a_1`$ are given by the same function of $`(\zeta,\lambda)`$. Every row also has exactly one site $`(\zeta',\lambda')`$ with $`A-t'\le\zeta'\le A-1`$; a row of the middle receives $`\Phi(\zeta'+t',\lambda'-1)`$, and, applying $`sT/Z_0`$ times the invariance of the motif,

```math
\begin{aligned} \Phi(\zeta'+t_1'+sT,\ \lambda'-1)&=\Phi\bigl(\zeta'+t_1',\ \lambda'-1-(sT/Z_0)L_0\bigr)+\bigl(0,(sT/Z_0)J_0\bigr) \\ &=\Phi(\zeta'+t_1',\ \lambda'-1) \end{aligned}
```

by the hypotheses on $`T`$. Hence, on the sites with $`A-t_1'\le\zeta'\le A-1`$, the maps $`a`$ and $`a_1`$ are again given by the same function of $`(\zeta',\lambda')`$.

*Condition (S2).* Suppose that $`v_\mu(i)=v_\mu(i')`$ for two distinct rows of $`a`$. By Lemma [8.2](#lem-sixlocal) they have sites $`(\zeta,\lambda)`$ and $`(\zeta+d,\lambda'')`$, with $`0\le d\le 18`$, that satisfy [(26)](#eq-sixrule); translating both sites by the same multiple of $`(t',-1)`$, we may assume that $`-(A+2)\le\zeta\le B`$. If $`\zeta+d\le B_1`$, the two sites are sites of two distinct rows of the board of order $`6t_1`$, which receive the same offsets and levels as $`i`$ and $`i'`$: by Lemma [8.1](#lem-sixcoll) these rows contradict (S2) for $`a_1`$. If $`\zeta+d>B`$, we subtract $`t'`$ from both abscissas and add 1 to both second coordinates; the new abscissas lie between $`B-17-t'=-(A+20)`$ and $`B+18-t'=15-A\le A-1`$, hence in the common part of the second chart because $`-(A+20)\ge A-t_1'`$ is equivalent to $`L_1\ge 18`$, and we conclude in the same way. Otherwise $`B_1<\zeta+d\le B`$, so that $`\zeta\ge B_1-17\ge A+Z_0`$. Let $`m=\lfloor(\zeta-A)/Z_0\rfloor`$, and translate both sites by $`-m(Z_0,L_0)`$: the abscissas become $`\zeta-mZ_0\in[A,\,A+Z_0-1]`$ and $`\zeta-mZ_0+d\le A+Z_0+17\le B_1`$, both levels decrease by $`mJ_0`$, and the offsets do not change. The differences $`\Delta z`$, $`\Delta c`$, $`\Delta\lambda`$, $`\Delta J`$ are the same, and we are back to the first case.

*Conditions (T1) and (T2).* If a row of $`a`$ took one of the forbidden values $`et+f`$, it would have, by Lemma [8.3](#lem-sixspecial) and [(27)](#eq-sixwindow), a site $`(z,\lambda)`$ in the domain of the seam with $`\mu z=3(c-f)`$ and $`\mu\lambda\equiv 3\omega(J-e)`$. The row of the board of order $`6t_1`$ with this site receives the same offset and level, so by Lemma [8.3](#lem-sixspecial) it takes the value $`et_1+f`$, which (T1) or (T2) forbids for $`a_1`$. As $`a`$, $`\delta_a`$ and $`\sigma_a`$ are injective on $`n-4`$ rows, each of them omits exactly four values, which are therefore those of (T1) and (T2).

*Condition (T3).* Let $`i_k`$ be one of the six rows of (T3) for $`a`$; it exists and is unique by what precedes. By Lemma [8.3](#lem-sixspecial) it has a site in the domain of the seam, and the row of the board of order $`6t_1`$ that has this site is the row $`i_k`$ of $`a_1`$. By Lemma [8.4](#lem-sixrows) the integer $`\lfloor i/t\rfloor`$ and the property of being a multiple of $`t`$ only depend on the fundamental site of the row, that is, on this site $`(z,\lambda)`$ if $`z\ge 0`$ and on $`(z+t',\lambda-1)`$ if $`z<0`$: they are the same for both rows. The inequalities of (T3), which are of the form $`i\ge kt`$ or $`i\ge kt+1`$, thus hold for $`a`$ because they hold for $`a_1`$.

*Condition (S1).* Let $`i`$ be a row of $`a`$, with site $`(\zeta,\lambda)`$ in the first chart, offset $`c`$ and level $`J`$. By Lemma [8.4](#lem-sixrows) we have to show that the row with the site $`(-3-\zeta,-\lambda)`$ receives $`(-4-c,-J)`$. If $`\zeta<A`$ both sites are in the domain of the seam, and this follows from (S1) for $`a_1`$. Otherwise let $`m\ge 0`$ be such that $`\zeta_1=\zeta-mZ_0`$ lies between $`A`$ and $`B_1`$. The row of $`a_1`$ with the site $`(\zeta_1,\lambda-mL_0)`$ receives $`\Phi(\zeta_1,\lambda-mL_0)=(c,\,J-mJ_0)`$, and (S1) for $`a_1`$ gives $`\Phi(-3-\zeta_1+t_1',\,-\lambda+mL_0-1)=(-4-c,\,-J+mJ_0)`$. The row we are interested in receives $`\Phi(-3-\zeta+t',\,-\lambda-1)`$. Now $`-3-\zeta+t'=(-3-\zeta_1+t_1')+(sT/Z_0-m)Z_0`$, so that, by the invariance of the motif and because $`(sT/Z_0)(L_0,J_0)`$ vanishes,

```math
\begin{aligned} \Phi(-3-\zeta+t',\,-\lambda-1)&=\Phi(-3-\zeta_1+t_1',\,-\lambda-1+mL_0)+(0,-mJ_0) \\ &=(-4-c,\,-J). \end{aligned}
```

The last assertion follows from Proposition [6.5](06-even-orders.md#prop-tworows). ∎

The proof only uses $`a_1`$. In practice we start from a smaller map $`a_0=a[\Sigma,\Phi;t_0]`$, whose middle is shorter, and we check by computer that $`a_0`$ and the maps obtained from it by successive insertions, up to the first one, $`a_1`$, whose middle has length at least $`18+Z_0`$, satisfy the hypotheses of Proposition [6.5](06-even-orders.md#prop-tworows); Theorem [8.6](#thm-pumpsix), applied to $`a_1`$, then gives all the following ones. For $`t`$ odd one insertion is enough in all our examples: $`a_1=a[\Sigma,\Phi;t_0+T]`$.

<a id="sec-sixbases"></a>

## 8.3. Odd $`t`$: base maps and proof of
Theorem [1.9](01-introduction.md#thm-sixodd) and Corollary [1.10](01-introduction.md#cor-twelve)

Under [(24)](#eq-linmod), the hypotheses of Proposition [6.5](06-even-orders.md#prop-tworows) form an exact cover problem: each pair of rows $`\{i,n-1-i\}`$ must receive a value, and each value of $`a`$, $`\delta_a`$ and $`\sigma_a`$ that is not omitted must be taken once. To find a map with an invariant middle we let the motif be unknown as well: a class of rows of the middle that are deduced from one another by the translation receives its values in a single step. We solved these problems with the dancing links algorithm \[[30](references.md#ref-Knuth4B)\], with $`A=16`$ and $`Z_0=12`$. The running time of a randomised run is heavy-tailed, and it is essential to restart often: with runs of $`5\times 10^4`$ to $`10^6`$ nodes, a map with an invariant middle was found within one minute to one hour on five to nine cores for seven of the orders of Table [6](#tab-sixbases) with $`t_0`$ coprime to 6, and within two seconds and 42 minutes for $`t_0=63`$ and $`t_0=69`$. Once a motif is known for one value of $`t_0`$, the seam for another value of $`t_0`$ in the same class modulo 12 is found in less than a second, the motif being kept: the maps for $`t_0=71`$, 83, 73, 85 and 91 were obtained in this way from those for 59, 61 and 67.

<a id="tab-sixbases"></a>

**Table 6.** The 14 base maps of [Appendix F](appendix-f-base-maps-for-multiples-of-6.md#app-sixbases) for odd $`t`$: order, translation under which the middle is invariant, and step $`T`$ of Theorem [8.6](#thm-pumpsix). The map of order $`6t_0`$ gives a map of order $`6t`$ for every $`t\ge t_0`$ with $`t\equiv t_0\pmod T`$.

| $`t_0`$ | $`n_0=6t_0`$ | translation $`(Z_0,L_0,J_0)`$ | $`T`$ | $`t_0\bmod T`$ |
|--:|--:|:-:|--:|--:|
| 59 | 354 | $`(12,12,0)`$ | 36 | 23 |
| 61 | 366 | $`(12,6,0)`$ | 36 | 25 |
| 63 | 378 | $`(12,0,0)`$ | 12 | 3 |
| 65 | 390 | $`(12,12,0)`$ | 36 | 29 |
| 67 | 402 | $`(12,6,0)`$ | 36 | 31 |
| 69 | 414 | $`(12,0,0)`$ | 12 | 9 |
| 71 | 426 | $`(12,12,0)`$ | 36 | 35 |
| 73 | 438 | $`(12,6,0)`$ | 36 | 1 |
| 77 | 462 | $`(12,12,0)`$ | 36 | 5 |
| 79 | 474 | $`(12,6,0)`$ | 36 | 7 |
| 83 | 498 | $`(12,12,0)`$ | 36 | 11 |
| 85 | 510 | $`(12,6,0)`$ | 36 | 13 |
| 89 | 534 | $`(12,12,0)`$ | 36 | 17 |
| 91 | 546 | $`(12,6,0)`$ | 36 | 19 |

<a id="prop-sixbases"></a>

> **Proposition 8.7** (computer verification)**.** For each row of Table [6](#tab-sixbases), with its values of $`t_0`$, $`n_0`$, $`(Z_0,L_0,J_0)`$ and $`T`$, the map $`a_0`$ of order $`n_0`$ given in [Appendix F](appendix-f-base-maps-for-multiples-of-6.md#app-sixbases) satisfies (S1), (S2) and (T1)–(T3) and is linear modulo $`t_0`$; with $`A=16`$ it is of the form $`a[\Sigma,\Phi;t_0]`$, where the motif $`\Phi`$ is invariant under $`(Z_0,L_0,J_0)`$; the integer $`T`$ satisfies the conditions of Theorem [8.6](#thm-pumpsix); and the map $`a_1=a[\Sigma,\Phi;t_0+T]`$, whose middle has length at least 30, satisfies (S1), (S2) and (T1)–(T3).

(The middle of $`a_0`$ has at least $`Z_0`$ consecutive abscissas, so that it determines the motif.)

*Proof of Theorem [1.9](01-introduction.md#thm-sixodd).* Let $`t\ge 3`$ be odd. Suppose first that $`t`$ is coprime to 6. The twelve values of $`t_0`$ coprime to 6 in Table [6](#tab-sixbases) represent the twelve invertible classes modulo 36, so that, by Proposition [8.7](#prop-sixbases) and Theorem [8.6](#thm-pumpsix), $`\chi(Q_{6t})=6t`$ as soon as $`t`$ is at least the value of $`t_0`$ of its class. The integers coprime to 6 that are smaller than this value are 5, 7, 11, 13, 17, 19, 23, 25, 29, 31, 35, 37, 41, 43, 47, 49, 53 and 55. For $`t=5`$ the order 30 is known \[[24](references.md#ref-VasquezVimont2018)\]; for $`t=35`$, 49, 55 we use Theorem [1.1](01-introduction.md#thm-product), since $`210=42\cdot 5`$, $`294=42\cdot 7`$ and $`330=66\cdot 5`$; for the fourteen other values the order $`6t`$ is in [Appendix C](appendix-c-maps-for-multiples-of-6.md#app-36). Suppose now that 3 divides $`t`$. The values $`t_0=63`$ and $`t_0=69`$, with $`T=12`$, give all the $`t\equiv 3\pmod 6`$ from 63 on. Below, 18 is known \[[21](references.md#ref-Vasquez2006)\]; the orders 54, 90, 126 and 162 are in [Appendix C](appendix-c-maps-for-multiples-of-6.md#app-36); and $`198=18\cdot 11`$, $`234=18\cdot 13`$, $`270=54\cdot 5`$, $`306=18\cdot 17`$ and $`342=18\cdot 19`$ follow from Theorem [1.1](01-introduction.md#thm-product). ∎

Corollary [1.10](01-introduction.md#cor-twelve) follows from Theorem [1.9](01-introduction.md#thm-sixodd) and Corollary [1.6](01-introduction.md#cor-all).

<a id="sec-sixeven"></a>

## 8.4. Even $`t`$: base maps and proof of
Theorems [1.11](01-introduction.md#thm-sixeven) and [1.12](01-introduction.md#thm-main)

For even $`t`$ we have $`t'=t/2`$ and $`n=12t'`$; there are twelve rows for each abscissa instead of six, and seven offsets instead of four. The exact cover problem of Section [8.3](#sec-sixbases) is formulated in the same way. We used the translation $`(Z_0,L_0,J_0)=(6,0,0)`$, which reads $`a(i+2)=a(i)-4`$ on the middle, so that the rows of the middle form 36 classes, and $`T=6`$: an insertion of periods increases $`t'`$ by 6 and $`n`$ by 72. For $`t=100`$, for instance, the problem has 2302 items and 9617 options when $`A=16`$, and $`10\,625`$ options when $`A=18`$.

These problems turned out to be much harder than those for odd $`t`$. We ran the same randomised search, restarted after at most $`5\times 10^4`$ to $`2\times 10^5`$ nodes, in batches of $`2\times 10^7`$ nodes, which take about 100 seconds on one core. With $`A=16`$, a map of order 648 was found after about $`7\times 10^3`$ batches (a second search of $`2\times 10^4`$ batches for the same order found no other one), a map of order 624 after about $`9\times 10^4`$ batches, and a map of order 612 after about $`1.1\times 10^5`$ batches. For the order 600, about $`3.5\times 10^5`$ batches with $`A=16`$ found nothing; a map was found with the wider seam $`A=18`$, after about $`1.2\times 10^5`$ batches, and its middle is not invariant on the abscissas allowed by $`A=16`$. Altogether these searches took about $`2\times 10^4`$ core-hours. The map of order 576 is obtained from the map of order 648 by deleting one period of its middle.

<a id="tab-sixevenbases"></a>

**Table 7.** The 4 base maps of [Appendix F](appendix-f-base-maps-for-multiples-of-6.md#app-sixbases) for even $`t`$: order, $`t_0'=t_0/2`$, value of $`A`$ in Definition [8.5](#def-seam), translation under which the middle is invariant, step $`T`$ of Theorem [8.6](#thm-pumpsix), value $`t_1`$ to which this theorem is applied, and length of the middle of $`a_1=a[\Sigma,\Phi;t_1]`$. The map of order $`6t_0`$ gives a map of order $`12t'`$ for every $`t'\ge t_0'`$ with $`t'\equiv t_0'\pmod T`$.

| $`t_0`$ | $`n_0=6t_0`$ | $`t_0'`$ | $`A`$ | translation $`(Z_0,L_0,J_0)`$ | $`T`$ | $`t_0'\bmod T`$ | $`t_1`$ | middle |
|--:|--:|--:|--:|:-:|--:|--:|--:|--:|
| 96 | 576 | 48 | 16 | $`(6,0,0)`$ | 6 | 0 | 120 | 26 |
| 100 | 600 | 50 | 18 | $`(6,0,0)`$ | 6 | 2 | 124 | 24 |
| 102 | 612 | 51 | 16 | $`(6,0,0)`$ | 6 | 3 | 126 | 29 |
| 104 | 624 | 52 | 16 | $`(6,0,0)`$ | 6 | 4 | 116 | 24 |

<a id="prop-sixevenbases"></a>

> **Proposition 8.8** (computer verification)**.** For each row of Table [7](#tab-sixevenbases), with its values of $`t_0`$, $`n_0`$, $`A`$, $`(Z_0,L_0,J_0)`$, $`T`$ and $`t_1`$, the map $`a_0`$ of order $`n_0`$ given in [Appendix F](appendix-f-base-maps-for-multiples-of-6.md#app-sixbases) satisfies (S1), (S2) and (T1)–(T3) and is linear modulo $`t_0`$; it is of the form $`a[\Sigma,\Phi;t_0]`$, where the motif $`\Phi`$ is invariant under $`(Z_0,L_0,J_0)`$; the integer $`T`$ satisfies the conditions of Theorem [8.6](#thm-pumpsix); and the maps $`a[\Sigma,\Phi;t]`$ with $`t`$ even, $`t_0\le t\le t_1`$ and $`t'\equiv t_0'\pmod T`$ satisfy (S1), (S2) and (T1)–(T3). The middle of the last one, $`a_1=a[\Sigma,\Phi;t_1]`$, has length at least $`18+Z_0=24`$.

(As for odd $`t`$, the middle of $`a_0`$ has at least $`Z_0`$ consecutive abscissas, so that it determines the motif.)

*Proof of Theorem [1.11](01-introduction.md#thm-sixeven).* Let $`t\ge 2`$ be even, $`t'=t/2`$ and $`n=6t=12t'`$. If $`t'\le 47`$, then $`n\le564`$: the orders 12 and 24 are known \[[21](references.md#ref-Vasquez2006)\], and for $`36\le n\le564`$ the equality $`\chi(Q_n)=n`$ is given by Theorem [1.7](01-introduction.md#thm-six)(b). Let now $`t'\ge 48`$. If $`t'`$ is coprime to 6, then $`\chi(Q_{12t'})=12t'`$ by Theorem [1.1](01-introduction.md#thm-product), because $`\chi(Q_{12})=12`$. Otherwise $`t'`$ is congruent to 0, 2, 3 or 4 modulo 6, and Table [7](#tab-sixevenbases) contains a value $`t_0'\le t'`$ in the same class modulo 6, namely 48, 50, 51 or 52. If $`t\le t_1`$, the map $`a[\Sigma,\Phi;t]`$ satisfies the hypotheses of Proposition [6.5](06-even-orders.md#prop-tworows) by Proposition [8.8](#prop-sixevenbases); if $`t\ge t_1`$, it satisfies them by Theorem [8.6](#thm-pumpsix), applied to $`a_1`$. In both cases $`\chi(Q_{6t})=6t`$. ∎

*Proof of Theorem [1.12](01-introduction.md#thm-main).* For $`n\ge 11`$ the equality $`\chi(Q_n)=n`$ is given by Corollary [1.10](01-introduction.md#cor-twelve) if $`n`$ is not a multiple of 12, and by Theorem [1.11](01-introduction.md#thm-sixeven) otherwise. For $`n\in\{1,5,7\}`$ it is given by the cyclic colourings, and for $`n\in\{2,3,4,6,8,9,10\}`$ the values of $`\chi(Q_n)`$ recalled in the introduction are larger than $`n`$. ∎

<a id="sec-remarks8"></a>

## 8.5. Remarks

**Even $`t`$.** Lemmas [8.1](#lem-sixcoll)–[8.4](#lem-sixrows) and Theorem [8.6](#thm-pumpsix) are stated for both parities of $`t`$, and maps that are linear modulo $`t`$ exist for every even $`t`$ we tried (the orders 216 and 288 of [Appendix C](appendix-c-maps-for-multiples-of-6.md#app-36)). For even $`t`$, however, the base maps were much harder to find than for odd $`t`$ (Section [8.4](#sec-sixeven)): this search is by far the longest computation of this work, and we have no explanation for the difference. A map of the form $`a[\Sigma,\Phi;t]`$ for some value of $`A`$ is also of this form for every larger value of $`A`$ for which the middle still has $`Z_0`$ consecutive abscissas; a wider seam thus allows more maps, and for $`t_0=100`$ it was needed in practice. We do not know whether a map with an invariant middle exists for $`t_0=100`$ and $`A=16`$.

**The translations.** For $`t`$ coprime to 6, the maps $`i\mapsto(3i\bmod t,\ i\bmod 6)`$ and $`v\mapsto(v\bmod t,\ v\bmod 6)`$ are bijections, and the translations $`(12,6,0)`$, for $`t\equiv 1\pmod 6`$, and $`(12,12,0)`$, for $`t\equiv 5\pmod 6`$, are those for which the residue of $`a(i)+2i`$ modulo $`t`$ and the residue of $`a(i)`$ modulo 6 only depend on $`(3i\bmod t)\bmod 12`$ and on $`i\bmod 6`$. In both cases the smallest $`T`$ allowed by Theorem [8.6](#thm-pumpsix) is 36. For the two maps with $`3\mid t_0`$ the translation is $`(12,0,0)`$, which means $`a(i+4)=a(i)-8`$, and $`T=12`$. For the four maps with $`t_0`$ even the translation is $`(6,0,0)`$, which means $`a(i+2)=a(i)-4`$, and $`T=6`$.
