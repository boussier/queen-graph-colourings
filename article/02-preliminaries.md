<a id="sec-prelim"></a>

# 2. Preliminaries

## 2.1. Notation

Rows and columns of the $`n\times n`$ board are numbered from 0 to $`n-1`$, and the cell in row $`i`$ and column $`j`$ is denoted by $`(i,j)`$. The cells with a given value of $`j-i`$ form a *diagonal*, and those with a given value of $`j+i`$ form an *antidiagonal*; here $`j-i`$ and $`j+i`$ are integers, not residues. Two distinct cells $`(i,j)`$ and $`(i',j')`$ *attack* each other if $`i=i'`$, or $`j=j'`$, or $`j-i=j'-i'`$, or $`j+i=j'+i'`$. An $`n`$-colouring of $`Q_n`$ is a map from the cells to a set of $`n`$ colours such that attacking cells receive different colours; its colour classes then have exactly $`n`$ cells each, one in every row and one in every column.

Colours are the elements of $`\mathbb{Z}_n=\mathbb{Z}/n\mathbb{Z}`$. We freely identify a residue with its representative in $`\{0,\dots,n-1\}`$; when the distinction matters, $`\langle x\rangle`$ denotes the representative of $`x`$ in this set. The *half-turn* of the board is the map

```math
\rho(i,j)=(n-1-i,\;n-1-j).
```

It preserves rows, columns, diagonals and antidiagonals, hence the attack relation.

## 2.2. Cyclic squares

Let $`I\subseteq\{0,\dots,n-1\}`$ be a set of rows and let $`a\colon I\to\mathbb{Z}_n`$. We put

```math
L_a(i,j)=j-a(i)\in\mathbb{Z}_n \qquad (i\in I,\ 0\le j\le n-1),
```

so that row $`i`$ of $`L_a`$ is the row $`0,1,\dots,n-1`$ shifted cyclically by $`a(i)`$ positions to the right: colour $`k`$ lies in row $`i`$ at column $`\langle a(i)+k\rangle`$. We call $`a`$ a *shift sequence* and associate with it the two maps

```math
\delta_a(i)=a(i)-i,\qquad \sigma_a(i)=a(i)+i \qquad (i\in I),
```

with values in $`\mathbb{Z}_n`$.

<a id="lem-band"></a>

> **Lemma 2.1.** If $`a`$, $`\delta_a`$ and $`\sigma_a`$ are injective on $`I`$, then two cells of $`L_a`$ with the same colour never attack each other.

*Proof.* Let $`(i,j)`$ and $`(i',j')`$ be two cells of colour $`k`$ with $`i\ne i'`$, so that $`j\equiv a(i)+k`$ and $`j'\equiv a(i')+k \pmod n`$. If $`j=j'`$ then $`a(i)=a(i')`$. If $`j-i=j'-i'`$ then $`\delta_a(i)=\delta_a(i')`$, and if $`j+i=j'+i'`$ then $`\sigma_a(i)=\sigma_a(i')`$. Each case contradicts an injectivity hypothesis. ∎

When $`I`$ is the set of all rows, the hypothesis of Lemma [2.1](#lem-band) says that $`a`$ is a solution of the modular (or toroidal) $`n`$-queens problem. In the literature on Latin squares a permutation $`a`$ of $`\mathbb{Z}_n`$ with $`\delta_a`$ bijective is called an *orthomorphism*, and one for which $`\delta_a`$ and $`\sigma_a`$ are both bijective a *strong complete mapping* \[[33](references.md#ref-Evans2018)\]. For cyclic squares the sufficient condition of Lemma [2.1](#lem-band) is also necessary:

<a id="lem-cyclic"></a>

> **Lemma 2.2.** Let $`a\colon\{0,\dots,n-1\}\to\mathbb{Z}_n`$. The cyclic square $`L_a`$ is an $`n`$-colouring of $`Q_n`$ if and only if $`a`$, $`\delta_a`$ and $`\sigma_a`$ are bijections. Such an $`a`$ exists if and only if $`\gcd(n,6)=1`$.

*Proof.* Sufficiency is Lemma [2.1](#lem-band). Conversely, let $`L_a`$ be an $`n`$-colouring. Columns contain every colour, so $`a`$ is a bijection. Suppose $`\delta_a(i)=\delta_a(i')`$ with $`i<i'`$, and let $`k`$ be the colour of the cell $`(i,0)`$, that is, $`k=-a(i)`$. In row $`i'`$ this colour lies at column $`\langle a(i')-a(i)\rangle=\langle i'-i\rangle=i'-i`$, and the cells $`(i,0)`$ and $`(i',i'-i)`$ are on a common diagonal, a contradiction. Similarly, if $`\sigma_a(i)=\sigma_a(i')`$ with $`i<i'`$, the colour of the cell $`(i,n-1)`$ lies in row $`i'`$ at column $`n-1-(i'-i)`$, on the same antidiagonal. The last assertion is Pólya's theorem on the modular $`n`$-queens problem \[[6](references.md#ref-Polya1918)\]; for $`\gcd(n,6)=1`$ one can take $`a(i)=2i`$. ∎

Hence, when $`n`$ is divisible by 2 or 3, an $`n`$-colouring of $`Q_n`$ cannot be cyclic. The constructions of this paper keep as many cyclic rows as possible and modify the others.
