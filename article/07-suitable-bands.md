<a id="sec-evenfam"></a>

# 7. The even orders that admit a suitable band

The bands of [Appendix B](appendix-b-bands-for-even-orders.md#app-even) were found one at a time, and the searches of Section [6.2](06-even-orders.md#sec-evenexist) hardly go beyond $`n=150`$. In this section we apply to bands the method of Section [5](05-sequences-of-every-order.md#sec-infinite) and prove Theorem [1.5](01-introduction.md#thm-even). There is one new ingredient: the hypothesis of Proposition [6.3](06-even-orders.md#prop-even), which involves all colours and all rows, turns out to depend on the position of at most four rows of the band (Lemma [7.1](#lem-suitable)). A first consequence is that no band satisfies this hypothesis when $`n`$ is a multiple of 6 (Proposition [7.2](#prop-six)). For the other even orders we use bands that are linear up to a bounded perturbation, of slope $`1/3`$ modulo $`n/2`$ when 4 divides $`n`$ (Section [7.2](#sec-four)) and of slope 2 modulo $`n/2`$ otherwise (Section [7.3](#sec-twom)). In both cases all conditions can be read off a pattern on which they are local, and periods can be inserted (Theorems [7.6](#thm-pumpfour) and [7.10](#thm-pumptwo)). Theorem [1.5](01-introduction.md#thm-even) then follows from the existence of eight such bands, which were found by computer, and from the bands of [Appendix B](appendix-b-bands-for-even-orders.md#app-even).

We say that a band $`b`$ of order $`n=2h`$ is *suitable* if it satisfies the hypothesis of Proposition [6.3](06-even-orders.md#prop-even), that is, if for every $`t\in\mathbb{Z}_h`$ at least one of the classes $`t`$ and $`1-t`$ is direct-free.

<a id="sec-suitable"></a>

## 7.1. A characterisation of suitable bands

Let $`b`$ be a band of order $`n=2h`$. By (B1), $`\delta_b(n-1-i)=-1-\delta_b(i)`$ and $`\sigma_b(n-1-i)=-3-\sigma_b(i)`$ for $`1\le i\le n-2`$. Since $`n`$ is even, the involutions $`v\mapsto -1-v`$ and $`v\mapsto -3-v`$ of $`\mathbb{Z}_n`$ have no fixed point; they preserve the sets of values of $`\delta_b`$ and of $`\sigma_b`$, which have $`n-2`$ elements by (B2). Hence $`\delta_b`$ omits exactly two elements of $`\mathbb{Z}_n`$, which form a pair $`\{v,-1-v\}`$, and $`\sigma_b`$ omits exactly two elements, which form a pair $`\{w,-3-w\}`$. When they exist, we denote by $`i_A`$, $`i_B`$, $`i_C`$ and $`i_D`$ the rows such that

```math
\delta_b(i_A)=-1,\qquad \sigma_b(i_B)=h-2,\qquad \sigma_b(i_C)=-1,\qquad \delta_b(i_D)=h ;
```

each of them is unique by (B2).

<a id="lem-suitable"></a>

> **Lemma 7.1.** A band $`b`$ of order $`n=2h`$ is suitable if and only if one of the following two conditions holds.
>
> - **(I)** $`\delta_b`$ omits −1 and 0, $`\sigma_b`$ omits $`h-2`$ and $`h-1`$, and $`2\,i_C\ge 3h`$, $`2\,i_D+2\le h`$.
> - **(II)** $`\delta_b`$ omits $`h-1`$ and $`h`$, $`\sigma_b`$ omits −2 and −1, and $`2\,i_A\ge 3h`$, $`2\,i_B+2\le h`$.

In case (I) the rows $`i_A`$ and $`i_B`$ do not exist, whereas $`i_C`$ and $`i_D`$ do; in case (II) it is the opposite. The two cases exclude each other, and we say accordingly that a suitable band is *of type* I or *of type* II. In words: two of the four rows must be absent, a third one must lie in the last quarter of the board and the fourth one in the first quarter.

*Proof.* Let $`k`$ be a colour, and let $`x=\langle k-1\rangle`$ and $`y=\langle k+h-1\rangle`$ be the columns of the two cells $`(0,x)`$ and $`(n-1,y)`$ of $`D_k`$. In row $`i`$ of $`L_b`$, with $`1\le i\le n-2`$, colour $`k`$ lies in column $`p=\langle b(i)+k\rangle`$. The cells $`(0,x)`$ and $`(i,p)`$ lie on a common diagonal when $`p=x+i`$. Modulo $`n`$ this equation reads $`\delta_b(i)=-1`$, so that $`i=i_A`$; and for $`i=i_A`$ the two integers $`p`$ and $`x+i_A`$, which are congruent modulo $`n`$ and satisfy $`0\le p\le n-1`$ and $`0\le x+i_A\le 2n-3`$, are equal if and only if $`x+i_A\le n-1`$. The three other cases are similar: the cells $`(0,x)`$ and $`(i,p)`$ lie on a common antidiagonal when $`p=x-i`$, which reads $`\sigma_b(i)=-1`$ modulo $`n`$; the cells $`(n-1,y)`$ and $`(i,p)`$ lie on a common diagonal when $`p=y-(n-1-i)`$, which reads $`\delta_b(i)=h`$; and they lie on a common antidiagonal when $`p=y+(n-1-i)`$, which reads $`\sigma_b(i)=h-2`$. Consequently colour $`k`$ is direct-free if and only if the following four conditions hold, each of them being required only when the corresponding row exists:

```math
x\ge n-i_A,\qquad x\le i_C-1,\qquad y\le n-2-i_D,\qquad y\ge i_B+1 .
```

Let $`t\in\{1,\dots,h-1\}`$ and $`u=t-1`$. For the two colours $`t`$ and $`t+h`$ of the class $`t`$ the pair $`(x,y)`$ is $`(u,u+h)`$ and $`(u+h,u)`$ respectively. Hence the class $`t`$ is direct-free if and only if

<a id="eq-classfree"></a>

```math
u\ge n-i_A,\qquad u\ge i_B+1,\qquad u+h\le i_C-1,\qquad u+h\le n-2-i_D , \tag{13}
```

with the same convention. For the colours 0 and $`h`$ of the class 0 the pair $`(x,y)`$ is $`(n-1,h-1)`$ and $`(h-1,n-1)`$; as $`i_C\le n-2`$ and $`i_D\ge 1`$, the class 0 is direct-free if and only if the rows $`i_C`$ and $`i_D`$ do not exist, $`h-1\ge n-i_A`$ and $`h-1\ge i_B+1`$, the last two conditions being required only when the corresponding row exists.

Suppose that $`b`$ is suitable. Then the class 0 or the class 1 is direct-free.

*The class 1 is direct-free.* By [(13)](#eq-classfree) with $`u=0`$, the rows $`i_A`$ and $`i_B`$ do not exist. Thus $`\delta_b`$ omits −1, hence also 0, and $`\sigma_b`$ omits $`h-2`$, hence also $`h-1`$; in particular the rows $`i_C`$ and $`i_D`$ exist, and the class 0 is not direct-free. By [(13)](#eq-classfree), the direct-free classes are the classes $`t`$ with $`1\le t\le U+1`$, where $`U=\min(h-2,\ i_C-1-h,\ h-2-i_D)`$. For $`U+2\le t\le h-1`$ the class $`1-t=h+1-t`$ must therefore be direct-free, that is, $`h+1-t\le U+1`$; the strongest of these requirements is the one for $`t=U+2`$, which reads $`2(U+1)\ge h`$. Conversely, if the rows $`i_A`$ and $`i_B`$ do not exist and $`2(U+1)\ge h`$, then $`U\ge 0`$ and, for every $`t\in\mathbb{Z}_h`$, one of the classes $`t`$ and $`1-t`$ is direct-free. Finally $`2(U+1)\ge h`$ is equivalent to $`2(i_C-h)\ge h`$ and $`2(h-1-i_D)\ge h`$. This is case (I).

*The class 0 is direct-free.* Then the rows $`i_C`$ and $`i_D`$ do not exist, so that $`\sigma_b`$ omits −1 and −2, and $`\delta_b`$ omits $`h`$ and $`h-1`$; the rows $`i_A`$ and $`i_B`$ exist. By [(13)](#eq-classfree), the direct-free classes are 0 and the classes $`t`$ with $`V+1\le t\le h-1`$, where $`V=\max(n-i_A,\ i_B+1)`$. For $`2\le t\le V`$ the class $`h+1-t`$ must be direct-free, that is, $`h+1-t\ge V+1`$; the strongest requirement is the one for $`t=V`$, which reads $`2V\le h`$, that is, $`2\,i_A\ge 3h`$ and $`2\,i_B+2\le h`$. These two inequalities imply $`h-1\ge n-i_A`$ and $`h-1\ge i_B+1`$, and the converse is proved as before. This is case (II). ∎

If $`b`$ is a band, then so is $`b'=-b-2`$, and $`\delta_{b'}=-\sigma_b-2`$, $`\sigma_{b'}=-\delta_b-2`$. It follows that $`b`$ is a suitable band of type I if and only if $`b'`$ is a suitable band of type II. The square $`L_{b'}`$ is obtained from $`L_b`$ by reflecting the board in a vertical axis and replacing each colour $`k`$ by $`1-k`$.

<a id="prop-six"></a>

> **Proposition 7.2.** Let $`n`$ be a multiple of 6. There is no $`n`$-colouring of $`Q_n`$ whose rows $`1,\dots,n-2`$ are rows of a cyclic Latin square. In particular, there is no suitable band of order $`n`$.

*Proof.* Let $`n=2h`$ be even, and let $`c`$ be an $`n`$-colouring of $`Q_n`$ such that $`c(i,j)=j-b(i)`$ for $`1\le i\le n-2`$, where $`b\colon\{1,\dots,n-2\}\to\mathbb{Z}_n`$ is any map; (B1) is not assumed. We show that $`n`$ is not a multiple of 6. The second assertion follows by Proposition [6.3](06-even-orders.md#prop-even).

*Step 1: $`b`$, $`\delta_b`$ and $`\sigma_b`$ are injective.* Let $`i<i'`$ be two rows of $`\{1,\dots,n-2\}`$. The colour of the cell $`(i,0)`$ lies in row $`i'`$ in the column $`p=\langle b(i')-b(i)\rangle`$; as $`c`$ is a colouring, $`p\ne 0`$ and $`p\ne i'-i`$, that is, $`b(i')\ne b(i)`$ and $`\delta_b(i')\ne\delta_b(i)`$. The colour of the cell $`(i,n-1)`$ lies in row $`i'`$ in the column $`\langle b(i')-b(i)-1\rangle`$, which is different from $`n-1-(i'-i)`$, so that $`\sigma_b(i')\ne\sigma_b(i)`$. Hence $`b`$ omits exactly two elements $`o_1,o_2`$ of $`\mathbb{Z}_n`$, $`\delta_b`$ omits the elements of a set $`D`$ of size two, and $`\sigma_b`$ those of a set $`S`$ of size two. The sum of all elements of $`\mathbb{Z}_n`$ is $`h`$, and $`\sum_{i=1}^{n-2}i=h+1`$; as $`\delta_b(i)=b(i)-i`$ and $`\sigma_b(i)=b(i)+i`$, we get, in $`\mathbb{Z}_n`$,

<a id="eq-moments"></a>

```math
\textstyle\sum_{d\in D}d=o_1+o_2+h+1,\qquad \sum_{s\in S}s=o_1+o_2+h-1 . \tag{14}
```

*Step 2: the two border rows.* In the rows $`1,\dots,n-2`$, a colour $`k`$ occupies all columns except $`\langle k+o_1\rangle`$ and $`\langle k+o_2\rangle`$; it occupies these two columns in the rows 0 and $`n-1`$. Say that $`k`$ is *direct* if it lies in row 0 in the column $`\langle k+o_1\rangle`$, hence in row $`n-1`$ in the column $`\langle k+o_2\rangle`$, and *crossed* otherwise. Let $`X_1`$ be the set of the columns $`\langle k+o_1\rangle`$ for $`k`$ direct, let $`X_2`$ be the set of the columns $`\langle k+o_1\rangle`$ for $`k`$ crossed, and put $`e=o_2-o_1`$. The sets $`X_1`$ and $`X_2`$ partition $`\mathbb{Z}_n`$. In row 0 the direct colours occupy the columns of $`X_1`$ and the crossed ones those of $`X_2+e`$, so that $`X_2+e=X_2`$; in row $`n-1`$ the direct colours occupy the columns of $`X_1+e`$ and the crossed ones those of $`X_2`$, so that $`X_1+e=X_1`$. Consequently a cell of row 0 whose column $`x`$ belongs to $`X_1`$ has a direct colour $`k`$, with $`x=\langle k+o_1\rangle`$, and a cell of row $`n-1`$ whose column $`x`$ belongs to $`X_1`$ has a direct colour $`k`$, with $`x=\langle k+o_2\rangle`$; for $`x\in X_2`$ the colours are crossed, and $`o_1`$ and $`o_2`$ are exchanged.

*Step 3: the four corners.* Let $`k`$ be the colour of a corner cell, let $`o\in\{o_1,o_2\}`$ be such that the column of this cell is $`\langle k+o\rangle`$, and let $`i`$ be a row of $`\{1,\dots,n-2\}`$; the colour $`k`$ lies in row $`i`$ in the column $`p=\langle b(i)+k\rangle`$. If the corner is $`(0,0)`$ and $`\delta_b(i)=o`$, then $`p=i`$, and the cells $`(0,0)`$ and $`(i,i)`$ lie on a common diagonal. If the corner is $`(0,n-1)`$ and $`\sigma_b(i)=o`$, then $`p=n-1-i`$, on the antidiagonal of $`(0,n-1)`$. If the corner is $`(n-1,0)`$ and $`\sigma_b(i)=o-1`$, then $`p=n-1-i`$, on the antidiagonal of $`(n-1,0)`$. If the corner is $`(n-1,n-1)`$ and $`\delta_b(i)=o+1`$, then $`p=i`$, on the diagonal of $`(n-1,n-1)`$. Each case is excluded. Thus $`\delta_b`$ omits $`o`$ in the first case and $`o+1`$ in the fourth one, and $`\sigma_b`$ omits $`o`$ in the second case and $`o-1`$ in the third one. By Step 2 this gives:

- if $`0\in X_1`$, then $`o_1\in D`$ and $`o_2-1\in S`$; if $`0\in X_2`$, then $`o_2\in D`$ and $`o_1-1\in S`$;
- if $`n-1\in X_1`$, then $`o_1\in S`$ and $`o_2+1\in D`$; if $`n-1\in X_2`$, then $`o_2\in S`$ and $`o_1+1\in D`$.

*Step 4: the omitted values.* Suppose that 0 and $`n-1`$ both belong to $`X_1`$, so that $`o_1,o_2+1\in D`$ and $`o_2-1,o_1\in S`$. If $`o_1\ne o_2+1`$, then $`D=\{o_1,o_2+1\}`$ and [(14)](#eq-moments) gives $`h=0`$ in $`\mathbb{Z}_n`$, which is absurd; if $`o_1=o_2+1`$, then $`S=\{o_1-2,o_1\}`$ and [(14)](#eq-moments) again gives $`h=0`$. The case where 0 and $`n-1`$ both belong to $`X_2`$ is excluded in the same way. Therefore one of them belongs to $`X_1`$ and the other one to $`X_2`$; exchanging the names of $`o_1`$ and $`o_2`$, which exchanges $`X_1`$ and $`X_2`$, we may assume that $`0\in X_1`$ and $`n-1\in X_2`$. Then $`D=\{o_1,o_1+1\}`$ and $`S=\{o_2-1,o_2\}`$, and [(14)](#eq-moments) gives $`o_2=o_1+h`$. Replacing $`b`$ by $`b-o_1-1`$, which amounts to renaming the colours, we obtain a map $`b`$ which omits −1 and $`h-1`$, while $`\delta_b`$ omits −1 and 0 and $`\sigma_b`$ omits $`h-2`$ and $`h-1`$.

*Step 5: sums of squares.* Since $`n`$ is even, $`x^2`$ is well defined modulo $`2n`$ for $`x\in\mathbb{Z}_n`$, and $`\delta_b(i)^2+\sigma_b(i)^2\equiv 2\,b(i)^2+2\,i^2\pmod{2n}`$ for every row $`i`$. Let $`Q=\sum_{x=0}^{n-1}x^2=(n-1)n(2n-1)/6`$. We sum this congruence over the rows $`1,\dots,n-2`$. The sum of the squares of the values of $`\delta_b`$ is $`Q`$ minus the squares of the two values that $`\delta_b`$ omits, and similarly for $`\sigma_b`$ and for $`b`$; the sum of the $`i^2`$ is $`Q-(n-1)^2\equiv Q-1`$. We obtain

```math
\bigl(Q-1\bigr)+\bigl(Q-(h-2)^2-(h-1)^2\bigr)\equiv 2\bigl(Q-1-(h-1)^2\bigr)+2\bigl(Q-1\bigr)\pmod{2n},
```

that is, $`2Q\equiv 2h\pmod{2n}`$, hence $`Q\equiv h\pmod n`$. Now $`Q=h(2h-1)(4h-1)/3`$. If 3 divides $`h`$, let $`K=(2h-1)(4h-1)`$; then $`K`$ is odd, $`K\equiv 1\pmod 3`$ and $`Q-h=(h/3)(K-3)`$, so that $`Q\equiv h\pmod{2h}`$ would imply that 6 divides $`K-3`$, hence that 3 divides $`K`$, a contradiction. ∎

When $`3\nmid h`$ the integer $`(2h-1)(4h-1)/3`$ is odd, so that $`Q\equiv h\pmod n`$ holds and the argument gives no obstruction. Proposition [7.2](#prop-six) explains the zeros of Table [4](06-even-orders.md#tab-even) for $`n\in\{12,18,24,30\}`$, and it shows that the symmetry (B1) is not responsible for them: for a multiple of 6, a colouring cannot be cyclic outside its first and its last row. Steps 1 to 4 apply to every even $`n`$: when the rows $`1,\dots,n-2`$ of an $`n`$-colouring are cyclic, the values omitted by $`b`$, $`\delta_b`$ and $`\sigma_b`$ are, up to the names of the colours, those of a suitable band of type I.

<a id="sec-four"></a>

## 7.2. Orders divisible by 4

In this subsection $`n=4m`$, where $`m\ge 7`$ is an integer not divisible by 3; it may be even or odd. Thus $`h=2m`$ and 3 is invertible modulo $`n`$.

<a id="def-third"></a>

> **Definition 7.3.** A map $`b\colon\{1,\dots,n-2\}\to\mathbb{Z}_n`$ is *regular of slope $`1/3`$&#8203;* if for every row $`i`$ there are integers $`\omega(i)\in\{-2,-1,0,1\}`$, the *offset* of row $`i`$, and $`\theta(i)\in\{0,1\}`$ such that
>
> <a id="eq-third"></a>
>
> ```math
> 3\,\bigl(b(i)+1\bigr)\equiv i-\omega(i)+2m\,\theta(i) \pmod{4m} . \tag{15}
> ```

The pair $`(\omega(i),\theta(i))`$ is unique, because the eight integers $`-\omega+2m\theta`$ are distinct modulo $`4m`$. Condition [(15)](#eq-third) says that $`b(i)\equiv(i-\omega(i))/3-1`$ modulo $`n/2`$. As $`x\mapsto 3(x+1)`$ is a bijection of $`\mathbb{Z}_n`$, a regular map is determined by the left-hand side of [(15)](#eq-third), and, modulo $`4m`$,

<a id="eq-thirdds"></a>

```math
3\,\bigl(\delta_b(i)+1\bigr)\equiv -2i-\omega(i)+2m\,\theta(i),\qquad 3\,\bigl(\sigma_b(i)+1\bigr)\equiv 4i-\omega(i)+2m\,\theta(i) . \tag{16}
```

For a row $`i`$, $`0\le i\le n-1`$, we write

```math
2i=z+m\,u\qquad\text{with } 0\le z<m \text{ and } 0\le u\le 7,
```

and we call $`(z,u)`$ the *site* of row $`i`$. The sites are the pairs $`(z,u)`$ such that $`z+mu`$ is even; rows and sites are in one-to-one correspondence. The sites $`(0,0)`$ and $`(m-2,7)`$ of the rows 0 and $`n-1`$, which are not rows of a band, are called the *empty sites*. The *pattern* of a regular map $`b`$ is the map $`\Phi`$ defined on the non-empty sites by $`\Phi(z,u)=(\omega(i),\theta(i))`$, where $`i`$ is the row with site $`(z,u)`$; every map from the set of non-empty sites to $`\{-2,-1,0,1\}\times\{0,1\}`$ is the pattern of exactly one regular map.

<a id="lem-localfour"></a>

> **Lemma 7.4** (Collisions are local)**.** Let $`b`$ be regular of slope $`1/3`$, with pattern $`\Phi`$. Let $`i\ne i'`$ be two rows of $`\{1,\dots,n-2\}`$, with sites $`(z,u)`$ and $`(z',u')`$, let $`(\omega,\theta)=\Phi(z,u)`$ and $`(\omega',\theta')=\Phi(z',u')`$, and put $`d=\omega-\omega'`$. Then
>
> - $`b(i)=b(i')`$ if and only if there is $`c\in\{-1,0,1\}`$ such that $`z-z'=2d-cm`$ and $`u-u'\equiv 4(\theta'-\theta)+c\pmod 8`$;
> - $`\delta_b(i)=\delta_b(i')`$ if and only if there is $`c\in\{-1,0,1\}`$ such that $`z-z'=-d-cm`$ and $`u-u'\equiv 2(\theta-\theta')+c\pmod 4`$;
> - $`\sigma_b(i)=\sigma_b(i')`$ if and only if $`d`$ is even and there is $`c\in\{-1,0,1\}`$ such that $`z-z'=d/2-cm`$ and $`u-u'\equiv \theta'-\theta+c\pmod 2`$.

In the three cases $`z-z'=t-cm`$ with $`|t|\le R`$, where $`R=6`$: two sites in collision have first coordinates that differ by at most 6, either directly ($`c=0`$) or across the *seam* between $`z=m-1`$ and $`z=0`$ ($`c=\pm 1`$). As before we speak of *$`b`$-*, *$`\delta`$-* and *$`\sigma`$-collisions* between two distinct non-empty sites.

*Proof.* By [(15)](#eq-third), $`b(i)=b(i')`$ reads $`i-i'\equiv d+2m(\theta'-\theta)\pmod{4m}`$, that is, $`2i-2i'\equiv 2d+4m(\theta'-\theta)\pmod{8m}`$, or

```math
(z-z'-2d)+m\bigl(u-u'-4(\theta'-\theta)\bigr)\equiv 0 \pmod{8m} .
```

The integer $`z-z'-2d`$ is then a multiple of $`m`$; as its absolute value is at most $`(m-1)+6<2m`$, it is equal to $`-cm`$ with $`c\in\{-1,0,1\}`$, and there remains $`u-u'-4(\theta'-\theta)-c\equiv 0\pmod 8`$. The converse is clear. By [(16)](#eq-thirdds), $`\delta_b(i)=\delta_b(i')`$ reads $`2i-2i'\equiv -d+2m(\theta-\theta')\pmod{4m}`$, that is, $`(z-z'+d)+m(u-u'-2(\theta-\theta'))\equiv 0\pmod{4m}`$, and we conclude in the same way. Finally $`\sigma_b(i)=\sigma_b(i')`$ reads $`2(2i-2i')\equiv d+2m(\theta'-\theta)\pmod{4m}`$. This forces $`d`$ to be even, and is then equivalent to $`2i-2i'\equiv d/2+m(\theta'-\theta)\pmod{2m}`$, that is, to $`(z-z'-d/2)+m(u-u'-(\theta'-\theta))\equiv 0\pmod{2m}`$. ∎

Let $`b`$ be regular of slope $`1/3`$, with pattern $`\Phi`$. A non-empty site $`(z,u)`$, with $`\Phi(z,u)=(\omega,\theta)`$, is called

- an *$`A`$-site* if $`(z,\omega)\in\{(0,0),(2,-2)\}`$ and $`u\equiv 2\theta\pmod 4`$;
- a *$`B`$-site* if $`(z,\omega)\in\{(m-1,1),(m-2,-1)\}`$ and $`u\equiv\theta\pmod 2`$;
- a *$`C`$-site* if $`(z,\omega)=(0,0)`$ and $`u\equiv\theta\pmod 2`$, or $`(z,\omega)=(m-1,-2)`$ and $`u\equiv\theta+1\pmod 2`$;
- a *$`D`$-site* if $`(z,\omega)\in\{(m-2,-1),(m-4,1)\}`$ and $`u\equiv 2\theta+1\pmod 4`$.

A site $`(z,u)`$ is *high* if $`u\ge 6`$, and *low* if $`u=0`$, or $`u=1`$ and $`z\le m-2`$. The *mirror* of the site $`(z,u)`$ is $`(m-2-z,\,7-u)`$ if $`z\le m-2`$, and $`(m-1,\,6-u)`$ if $`z=m-1`$. We denote by $`\iota`$ the involution $`(\omega,\theta)\mapsto(-1-\omega,\,\theta)`$.

<a id="lem-patternfour"></a>

> **Lemma 7.5.** A map $`b`$ that is regular of slope $`1/3`$, with pattern $`\Phi`$, is a suitable band of type I if and only if the following four conditions hold.
>
> - **(Q1)** The value of $`\Phi`$ at the mirror of any non-empty site $`(z,u)`$ is $`\iota\bigl(\Phi(z,u)\bigr)`$.
> - **(Q2)** No two sites are in $`b`$-collision, in $`\delta`$-collision or in $`\sigma`$-collision.
> - **(Q3)** There is no $`A`$-site and no $`B`$-site.
> - **(Q4)** Every $`C`$-site is high and every $`D`$-site is low.
>
> It is a suitable band of type II if and only if (Q1) and (Q2) hold, there is no $`C`$-site and no $`D`$-site, every $`A`$-site is high and every $`B`$-site is low.

*Proof.* If $`2i=z+mu`$, then $`2(n-1-i)=8m-2-z-mu`$, which is $`(m-2-z)+m(7-u)`$ if $`z\le m-2`$ and $`(m-1)+m(6-u)`$ if $`z=m-1`$. Hence the site of row $`n-1-i`$ is the mirror of the site of row $`i`$, and the two empty sites are exchanged. By [(15)](#eq-third), the relation $`b(n-1-i)=n-2-b(i)`$ reads $`(-1-i)-\omega'+2m\theta'\equiv -i+\omega-2m\theta\pmod{4m}`$, where $`\omega'=\omega(n-1-i)`$ and $`\theta'=\theta(n-1-i)`$, that is, $`1+\omega+\omega'\equiv 2m(\theta+\theta')`$. As $`|1+\omega+\omega'|\le 3<2m`$, this means $`\omega'=-1-\omega`$ and $`\theta'=\theta`$. Hence (B1) is equivalent to (Q1), and (B2) is equivalent to (Q2) by Lemma [7.4](#lem-localfour).

Assume that $`b`$ is a band, and let $`i`$ be a row, with site $`(z,u)`$ and $`\Phi(z,u)=(\omega,\theta)`$. We use [(16)](#eq-thirdds) and $`2i=z+mu`$.

- $`\delta_b(i)=-1`$ reads $`(z+\omega)+m(u-2\theta)\equiv 0\pmod{4m}`$. As $`-2\le z+\omega\le m`$, either $`z+\omega=0`$ or $`z+\omega=m`$. In the second case $`\omega=1`$, $`z=m-1`$ and $`u-2\theta+1\equiv 0\pmod 4`$, so that $`u`$ is odd and $`z+mu=m(1+u)-1`$ is odd, which is impossible. Hence $`z=-\omega`$ and $`u\equiv 2\theta\pmod 4`$; then $`u`$ is even, so $`z`$ is even, and $`(z,\omega)`$ is $`(0,0)`$ or $`(2,-2)`$: the site of $`i`$ is an $`A`$-site.
- $`\sigma_b(i)=h-2`$ reads $`(2z-\omega+3)+2m(u+\theta-1)\equiv 0\pmod{4m}`$, because $`3(h-1)\equiv 2m-3`$. As $`2\le 2z-\omega+3\le 2m+3`$, we get $`2z-\omega+3=2m`$, so that $`\omega`$ is odd, $`(z,\omega)`$ is $`(m-1,1)`$ or $`(m-2,-1)`$, and $`u+\theta`$ is even: a $`B`$-site.
- $`\sigma_b(i)=-1`$ reads $`(2z-\omega)+2m(u+\theta)\equiv 0\pmod{4m}`$. As $`-1\le 2z-\omega\le 2m`$, either $`(z,\omega)=(0,0)`$ and $`u+\theta`$ is even, or $`(z,\omega)=(m-1,-2)`$ and $`u+\theta`$ is odd: a $`C`$-site.
- $`\delta_b(i)=h`$ reads $`(z+\omega+3)+m(u-2\theta+2)\equiv 0\pmod{4m}`$, because $`3(h+1)\equiv 2m+3`$. As $`1\le z+\omega+3\le m+3`$, we get $`z+\omega+3=m`$ and $`u\equiv 2\theta+1\pmod 4`$; then $`u`$ is odd, and $`z+mu=m(1+u)-3-\omega`$ is even only if $`\omega`$ is odd, so that $`(z,\omega)`$ is $`(m-2,-1)`$ or $`(m-4,1)`$: a $`D`$-site.

In each case the converse is read off the same congruences. Finally $`2i\ge 3h=6m`$ means $`z+mu\ge 6m`$, that is, $`u\ge 6`$; and $`2i+2\le h=2m`$ means $`z+mu\le 2m-2`$, that is, $`u=0`$, or $`u=1`$ and $`z\le m-2`$. The statement is now a reformulation of Lemma [7.1](#lem-suitable). ∎

Nothing in conditions (Q1)–(Q4) depends on $`m`$, except the position of the seam: collisions relate neighbouring columns, and the $`A`$-, $`B`$-, $`C`$- and $`D`$-sites lie in the columns 0, 2, $`m-4`$, $`m-2`$ and $`m-1`$. This makes the insertion of periods simpler than in Section [5.2](05-sequences-of-every-order.md#sec-pump).

<a id="thm-pumpfour"></a>

> **Theorem 7.6** (Insertion of periods, orders $`4m`$)**.** Let $`b_0`$ be a suitable band of order $`4m_0`$ that is regular of slope $`1/3`$, and let $`\Phi_0`$ be its pattern. Let $`q`$ be a positive even integer and $`a\ge 3`$ an integer, let $`I=[a,\,m_0-2-a]`$, and suppose that
>
> - **(J1)** $`\Phi_0(z+q,u)=\Phi_0(z,u)`$ for every $`u`$ whenever $`z`$ and $`z+q`$ belong to $`I`$;
> - **(J2)** $`I`$ has at least $`q+6`$ elements, that is, $`m_0-1-2a\ge q+6`$.
>
> For an integer $`s\ge 0`$ let $`m_s=m_0+sq`$ and $`I_s=[a,\,m_s-2-a]`$, and for $`0\le z\le m_s-1`$ and $`0\le u\le 7`$ put
>
> <a id="eq-phisfour"></a>
>
> ```math
> \Phi_s(z,u)= \begin{cases} \Phi_0(z,u) & \text{if } z<a,\\ \Phi_0(z-sq,\,u) & \text{if } z>m_s-2-a,\\ \Phi_0\bigl(a+((z-a)\bmod q),\,u\bigr) & \text{if } z\in I_s, \end{cases} \tag{17}
> ```
>
> where $`\Phi_s(z,u)`$ is undefined when the right-hand side is. Then, for every $`s\ge 0`$ such that $`3\nmid m_s`$, $`\Phi_s`$ is the pattern of a suitable band of order $`4m_s`$ that is regular of slope $`1/3`$, of the same type as $`b_0`$.

In the third case of [(17)](#eq-phisfour) the integer $`a+((z-a)\bmod q)`$ belongs to $`[a,\,a+q-1]`$, which is contained in $`I`$ by (J2). Figure [4](#fig-band) shows an example.

<a id="fig-band"></a>

<p align="center"><img src="figures/fig-band.svg" width="680" alt="fig-band"></p>

**Figure 4.** Insertion of periods for bands. Top: the pattern $`\Phi_0`$ of the base band of order $`76=4\cdot19`$ (see [Appendix E](appendix-e-base-bands.md#app-evenbases)). Bottom: the pattern $`\Phi_1`$ of the suitable band of order $`100=4\cdot25`$ obtained from it by Theorem [7.6](#thm-pumpfour) with $`q=6`$ and $`s=1`$. Each column corresponds to a value of $`z`$ and each row to a value of $`u\in\{0,\dots,7\}`$; the cells that are not sites are left blank and the two empty sites are hatched. For a site with $`\Phi(z,u)=(\omega,\theta)`$, the four values $`\omega=-2,-1,0,1`$ are represented in this order by black, dark grey, light grey and white, and a dot marks the sites with $`\theta=1`$. The frames delimit the intervals $`I=[3,14]`$ and $`I_1=[3,20]`$, on which the patterns have period 6. The figure was typeset directly from the bands.

*Proof of Theorem [7.6](#thm-pumpfour).* In each case of [(17)](#eq-phisfour) the column $`z_0`$ at which $`\Phi_0`$ is evaluated has the parity of $`z`$, because $`q`$ is even, and $`m_s`$ has the parity of $`m_0`$. Hence $`(z,u)`$ is a site for $`m_s`$ if and only if $`(z_0,u)`$ is a site for $`m_0`$. The empty site $`(0,0)`$ falls under the first case and is read at $`(0,0)`$; the empty site $`(m_s-2,7)`$ falls under the second case and is read at $`(m_0-2,7)`$; and the columns read in the third case belong to $`I`$, which contains neither 0 nor $`m_0-2`$. So $`\Phi_s`$ is defined exactly on the non-empty sites: it is the pattern of a regular map $`b_s`$, which exists because $`3\nmid m_s`$. By Lemma [7.5](#lem-patternfour) we have to show that $`\Phi_s`$ satisfies (Q1), (Q2) and the two remaining conditions of the type of $`b_0`$, knowing that $`\Phi_0`$ does. An equality between two values of patterns means that both sides are defined at the same time and equal.

*Step 1: three descriptions of $`\Phi_s`$.* By (J1), $`\Phi_0(z,u)=\Phi_0(a+((z-a)\bmod q),u)`$ for every $`z\in I`$. Hence

<a id="eq-f1"></a>
<a id="eq-f2"></a>
<a id="eq-f3"></a>

```math
\begin{align} \Phi_s(z,u)&=\Phi_0(y,u) &&\text{for } z\in I_s,\ y\in I,\ y\equiv z\ (\mathrm{mod}\ q), \tag{18} \\ \Phi_s(z,u)&=\Phi_0(z,u) &&\text{for } 0\le z\le m_0-2-a, \tag{19} \\ \Phi_s(z,u)&=\Phi_0(z-sq,\,u) &&\text{for } a+sq\le z\le m_s-1. \tag{20} \end{align}
```

Indeed [(18)](#eq-f1) is the definition; [(19)](#eq-f2) is the definition if $`z<a`$, and otherwise $`z\in I\cap I_s`$ and [(18)](#eq-f1) applies with $`y=z`$; [(20)](#eq-f3) is the definition if $`z>m_s-2-a`$, and otherwise $`z\in I_s`$, $`z-sq\in I`$ and [(18)](#eq-f1) applies with $`y=z-sq`$.

*Step 2: (Q2).* Suppose that two distinct non-empty sites $`(z,u)`$ and $`(z',u')`$ are in collision for $`\Phi_s`$, with values $`(\omega,\theta)`$ and $`(\omega',\theta')`$. By Lemma [7.4](#lem-localfour), $`z-z'=t-cm_s`$ and $`u-u'\equiv j+c\pmod k`$, where $`|t|\le 6`$, $`c\in\{-1,0,1\}`$, and where $`t`$, $`j`$ and $`k`$ only depend on the kind of the collision and on the values $`(\omega,\theta)`$ and $`(\omega',\theta')`$. We claim that there are two columns $`y`$ and $`y'`$ such that

<a id="eq-f4"></a>

```math
\Phi_0(y,u)=(\omega,\theta),\qquad \Phi_0(y',u')=(\omega',\theta'),\qquad y-y'=t-cm_0 . \tag{21}
```

By Lemma [7.4](#lem-localfour) for $`\Phi_0`$, the sites $`(y,u)`$ and $`(y',u')`$ then satisfy the condition for a collision of the same kind. They are distinct: otherwise $`u=u'`$ and $`t=cm_0`$, hence $`c=0`$ and $`t=0`$ because $`|t|\le 6<m_0`$, and $`z=z'`$. This contradicts (Q2) for $`\Phi_0`$.

To prove the claim, suppose first that $`c=0`$, so that $`|z-z'|\le 6`$, and let $`x_0=\min(z,z')`$. If $`x_0\ge a`$ and $`x_0+6\le m_s-2-a`$, the two columns belong to $`I_s`$; with $`y_0=a+((x_0-a)\bmod q)`$ we take $`y=y_0+(z-x_0)`$ and $`y'=y_0+(z'-x_0)`$, which belong to $`[a,\,a+q+5]\subseteq I`$ by (J2) and are congruent to $`z`$ and $`z'`$ modulo $`q`$, and [(18)](#eq-f1) gives [(21)](#eq-f4). If $`x_0<a`$, then $`z,z'\le a+5\le m_0-2-a`$ by (J2), and [(19)](#eq-f2) gives [(21)](#eq-f4) with $`y=z`$ and $`y'=z'`$. Otherwise $`x_0+6>m_s-2-a`$, hence $`x_0\ge m_s-7-a\ge a+sq`$ by (J2), and [(20)](#eq-f3) gives [(21)](#eq-f4) with $`y=z-sq`$ and $`y'=z'-sq`$. Suppose now that $`c=1`$. Then $`z=z'+t-m_s`$, so that $`z\le 5`$ and $`z'\ge m_s-6`$. By [(19)](#eq-f2), $`\Phi_s(z,u)=\Phi_0(z,u)`$; by [(20)](#eq-f3), $`\Phi_s(z',u')=\Phi_0(z'-sq,u')`$, because $`m_s-6\ge a+sq`$ by (J2). With $`y=z`$ and $`y'=z'-sq`$ we have $`y-y'=t-m_s+sq=t-m_0`$, which is [(21)](#eq-f4). The case $`c=-1`$ is the same after exchanging the two sites.

*Step 3: (Q1).* Let $`(z,u)`$ be a non-empty site for $`m_s`$. If $`z<a`$, its mirror is $`(m_s-2-z,\,7-u)`$ and $`m_s-2-z>m_s-2-a`$, so that the value of $`\Phi_s`$ there is $`\Phi_0(m_0-2-z,\,7-u)=\iota(\Phi_0(z,u))=\iota(\Phi_s(z,u))`$ by (Q1) for $`\Phi_0`$. If $`m_s-2-a<z\le m_s-2`$, its mirror is $`(z_1,7-u)`$ with $`z_1=m_s-2-z<a`$, and $`\Phi_s(z_1,7-u)=\Phi_0(z_1,7-u)`$; as $`z_1=m_0-2-(z-sq)`$, the site $`(z_1,7-u)`$ is the mirror, for $`m_0`$, of the site $`(z-sq,u)`$, and (Q1) for $`\Phi_0`$ gives $`\Phi_0(z_1,7-u)=\iota(\Phi_0(z-sq,u))=\iota(\Phi_s(z,u))`$. If $`z=m_s-1`$, its mirror is $`(m_s-1,\,6-u)`$, where $`\Phi_s`$ takes the value $`\Phi_0(m_0-1,\,6-u)=\iota(\Phi_0(m_0-1,u))=\iota(\Phi_s(z,u))`$. Finally let $`z\in I_s`$. Its mirror is $`(z_1,7-u)`$ with $`z_1=m_s-2-z\in I_s`$. As $`I`$ has at least $`q`$ elements, we can choose $`y\in I`$ with $`y\equiv z\pmod q`$. Then $`y_1=m_0-2-y`$ belongs to $`I`$, because $`I`$ is symmetric, and $`y_1\equiv z_1\pmod q`$, because $`m_s\equiv m_0\pmod q`$. By [(18)](#eq-f1) and (Q1) for $`\Phi_0`$, $`\Phi_s(z_1,7-u)=\Phi_0(y_1,7-u)=\iota(\Phi_0(y,u))=\iota(\Phi_s(z,u))`$.

*Step 4: the conditions on the $`A`$-, $`B`$-, $`C`$- and $`D`$-sites.* These sites lie in the columns 0 and 2, or in the columns $`m-4`$, $`m-2`$ and $`m-1`$. As $`a\ge 3`$, the columns 0 and 2 fall under the first case of [(17)](#eq-phisfour) and the columns $`m_s-k`$, $`k\in\{1,2,4\}`$, under the second one: $`\Phi_s(z,u)=\Phi_0(z,u)`$ for $`z\in\{0,2\}`$ and $`\Phi_s(m_s-k,u)=\Phi_0(m_0-k,u)`$. The conditions that define the $`A`$-, $`B`$-, $`C`$- and $`D`$-sites, and those that define the high and the low sites, only involve the column located in this way (0, 2, or $`m-k`$), $`u`$ and the value of the pattern. Hence $`\Phi_s`$ has an $`A`$-site (or a $`B`$-, $`C`$-, $`D`$-site), high or low, exactly where $`\Phi_0`$ has one, and the conditions of Lemma [7.5](#lem-patternfour) on these sites, which hold for $`\Phi_0`$, hold for $`\Phi_s`$. ∎

<a id="sec-twom"></a>

## 7.3. Orders $`2m`$ with $`m`$ odd

In this subsection $`n=2m`$, where $`m\ge 37`$ is odd and not divisible by 3; thus $`h=m`$. The words regular, site, pattern, $`A`$-, $`B`$-, $`C`$- and $`D`$-site, high, low and mirror are redefined, and they keep their new meaning until the end of the subsection.

<a id="def-six"></a>

> **Definition 7.7.** A map $`b\colon\{1,\dots,n-2\}\to\mathbb{Z}_n`$ is *regular with six offsets* if for every row $`i`$ there are integers $`\omega(i)\in\{-3,-2,-1,0,1,2\}`$, the *offset* of row $`i`$, and $`\theta(i)\in\{0,1\}`$ such that
>
> <a id="eq-six"></a>
>
> ```math
> b(i)\equiv 2\,\bigl(i-\omega(i)\bigr)-1+m\,\theta(i) \pmod{2m} . \tag{22}
> ```

The pair $`(\omega(i),\theta(i))`$ is unique: modulo $`m`$ the six integers $`2(i-\omega)`$ are distinct, and $`\theta(i)`$ is the parity of $`b(i)+1`$. Thus $`b`$ is linear of slope 2 modulo $`n/2`$ up to a bounded perturbation. By [(22)](#eq-six),

<a id="eq-sixds"></a>

```math
\delta_b(i)+1\equiv i-2\omega(i)+m\,\theta(i),\qquad \sigma_b(i)+1\equiv 3i-2\omega(i)+m\,\theta(i) \pmod{2m} . \tag{23}
```

For a row $`i`$, $`0\le i\le n-1`$, we now write

```math
3i=z+m\,u\qquad\text{with } 0\le z<m \text{ and } 0\le u\le 5,
```

and we call $`(z,u)`$ the *site* of row $`i`$. The sites are the pairs $`(z,u)`$ such that $`z+mu`$ is a multiple of 3, and the *empty sites* are $`(0,0)`$ and $`(m-3,5)`$. The *pattern* $`\Phi`$ of a regular map is defined as before.

<a id="lem-localtwo"></a>

> **Lemma 7.8** (Collisions are local)**.** Let $`b`$ be regular with six offsets, with pattern $`\Phi`$. Let $`i\ne i'`$ be two rows of $`\{1,\dots,n-2\}`$, with sites $`(z,u)`$ and $`(z',u')`$, let $`(\omega,\theta)=\Phi(z,u)`$ and $`(\omega',\theta')=\Phi(z',u')`$, and put $`d=\omega-\omega'`$. Then
>
> - $`b(i)=b(i')`$ if and only if $`\theta=\theta'`$ and there is $`c\in\{-1,0,1\}`$ such that $`z-z'=3d-cm`$ and $`u-u'\equiv c\pmod 3`$;
> - $`\delta_b(i)=\delta_b(i')`$ if and only if there is $`c\in\{-1,0,1\}`$ such that $`z-z'=6d-cm`$ and $`u-u'\equiv 3(\theta'-\theta)+c\pmod 6`$;
> - $`\sigma_b(i)=\sigma_b(i')`$ if and only if there is $`c\in\{-1,0,1\}`$ such that $`z-z'=2d-cm`$ and $`u-u'\equiv \theta'-\theta+c\pmod 2`$.

In the three cases $`z-z'=t-cm`$ with $`|t|\le R`$, where now $`R=30`$.

*Proof.* By [(22)](#eq-six), $`b(i)=b(i')`$ reads $`2(i-i'-d)+m(\theta-\theta')\equiv 0\pmod{2m}`$. As $`m`$ is odd, this means $`\theta=\theta'`$ and $`i-i'\equiv d\pmod m`$, that is, $`\theta=\theta'`$ and $`(z-z'-3d)+m(u-u')\equiv 0\pmod{3m}`$. The integer $`z-z'-3d`$ is then a multiple of $`m`$; its absolute value is at most $`(m-1)+15<2m`$, so it is equal to $`-cm`$ with $`c\in\{-1,0,1\}`$, and there remains $`u-u'-c\equiv 0\pmod 3`$. By [(23)](#eq-sixds), $`\delta_b(i)=\delta_b(i')`$ reads $`i-i'\equiv 2d+m(\theta'-\theta)\pmod{2m}`$, that is, after multiplication by 3, $`(z-z'-6d)+m(u-u'-3(\theta'-\theta))\equiv 0\pmod{6m}`$; as $`|z-z'-6d|\le(m-1)+30<2m`$, we conclude in the same way. Finally $`\sigma_b(i)=\sigma_b(i')`$ reads $`3i-3i'\equiv 2d+m(\theta'-\theta)\pmod{2m}`$, that is, $`(z-z'-2d)+m(u-u'-(\theta'-\theta))\equiv 0\pmod{2m}`$. ∎

Let $`b`$ be regular with six offsets, with pattern $`\Phi`$. A non-empty site $`(z,u)`$, with $`\Phi(z,u)=(\omega,\theta)`$, is called

- an *$`A`$-site* if $`z=6\omega`$ and $`u\equiv 3\theta\pmod 6`$, or $`z=m+6\omega`$ and $`u\equiv 3\theta+5\pmod 6`$;
- a *$`B`$-site* if $`z=2\omega-1`$ and $`u+\theta`$ is odd, or $`z=m+2\omega-1`$ and $`u+\theta`$ is even;
- a *$`C`$-site* if $`z=2\omega`$ and $`u+\theta`$ is even, or $`z=m+2\omega`$ and $`u+\theta`$ is odd;
- a *$`D`$-site* if $`z=6\omega+3`$ and $`u\equiv 3\theta+3\pmod 6`$, or $`z=m+6\omega+3`$ and $`u\equiv 3\theta+2\pmod 6`$.

In each definition the first alternative requires $`z\ge 0`$ and the second one $`z\le m-1`$, so that these sites lie in the columns $`0,\dots,15`$ or in the columns $`m-18,\dots,m-1`$. A site of the columns $`0,\dots,15`$ is *high* if $`u=5`$ and *low* if $`u\le 1`$; a site of the columns $`m-18,\dots,m-1`$ is *high* if $`u\ge 4`$ and *low* if $`u=0`$. The *mirror* of the site $`(z,u)`$ is $`(m-3-z,\,5-u)`$ if $`z\le m-3`$, and $`(2m-3-z,\,4-u)`$ if $`z\in\{m-2,m-1\}`$. Again $`\iota(\omega,\theta)=(-1-\omega,\,\theta)`$.

<a id="lem-patterntwo"></a>

> **Lemma 7.9.** A map $`b`$ that is regular with six offsets, with pattern $`\Phi`$, is a suitable band of type I if and only if conditions (Q1)–(Q4) of Lemma [7.5](#lem-patternfour) hold, with the present definitions of the mirror, of the collisions (Lemma [7.8](#lem-localtwo)), of the $`A`$-, $`B`$-, $`C`$- and $`D`$-sites and of the high and the low sites. It is a suitable band of type II if and only if (Q1) and (Q2) hold, there is no $`C`$-site and no $`D`$-site, every $`A`$-site is high and every $`B`$-site is low.

*Proof.* If $`3i=z+mu`$, then $`3(n-1-i)=6m-3-z-mu`$, which is $`(m-3-z)+m(5-u)`$ if $`z\le m-3`$ and $`(2m-3-z)+m(4-u)`$ otherwise. Hence the site of row $`n-1-i`$ is the mirror of the site of row $`i`$. By [(22)](#eq-six), the relation $`b(n-1-i)=n-2-b(i)`$ reads $`2(1+\omega+\omega')\equiv m(\theta+\theta')\pmod{2m}`$ with the notation of the proof of Lemma [7.5](#lem-patternfour). As $`m`$ is odd, this forces $`\theta'=\theta`$, and then $`1+\omega+\omega'\equiv 0\pmod m`$, that is, $`\omega'=-1-\omega`$ because $`|1+\omega+\omega'|\le 5<m`$. Hence (B1) is equivalent to (Q1), and (B2) is equivalent to (Q2) by Lemma [7.8](#lem-localtwo).

Assume that $`b`$ is a band, and let $`i`$ be a row, with site $`(z,u)`$ and $`\Phi(z,u)=(\omega,\theta)`$. By [(23)](#eq-sixds) and $`3i=z+mu`$:

- $`\delta_b(i)=-1`$ reads $`(z-6\omega)+m(u+3\theta)\equiv 0\pmod{6m}`$; as $`-12\le z-6\omega\le m+17`$, either $`z=6\omega`$ and $`u\equiv 3\theta\pmod 6`$, or $`z=m+6\omega`$ and $`u+3\theta+1\equiv 0\pmod 6`$: an $`A`$-site;
- $`\delta_b(i)=h`$ reads $`(z-6\omega-3)+m(u+3\theta-3)\equiv 0\pmod{6m}`$; as $`-15\le z-6\omega-3\le m+14`$, either $`z=6\omega+3`$ and $`u\equiv 3\theta+3\pmod 6`$, or $`z=m+6\omega+3`$ and $`u\equiv 3\theta+2\pmod 6`$: a $`D`$-site;
- $`\sigma_b(i)=-1`$ reads $`(z-2\omega)+m(u+\theta)\equiv 0\pmod{2m}`$; as $`-4\le z-2\omega\le m+5`$, either $`z=2\omega`$ and $`u+\theta`$ is even, or $`z=m+2\omega`$ and $`u+\theta`$ is odd: a $`C`$-site;
- $`\sigma_b(i)=h-2`$ reads $`(z-2\omega+1)+m(u+\theta-1)\equiv 0\pmod{2m}`$; as $`-3\le z-2\omega+1\le m+6`$, either $`z=2\omega-1`$ and $`u+\theta`$ is odd, or $`z=m+2\omega-1`$ and $`u+\theta`$ is even: a $`B`$-site.

Finally $`2i\ge 3h`$ means $`2z+2mu\ge 9m`$. If $`z\le 15`$ then $`2z\le 30<m`$, and this holds for $`u=5`$ and fails for $`u\le 4`$; if $`z\ge m-18`$ then $`m\le 2z<2m`$, and this holds for $`u\ge 4`$ and fails for $`u\le 3`$. Similarly $`2i+2\le h`$ means $`2z+2mu+6\le 3m`$. If $`z\le 15`$ then $`2z+6\le 36\le m`$, and this holds for $`u\le 1`$ and fails for $`u\ge 2`$; if $`z\ge m-18`$ then $`m<2z+6\le 2m+4`$, and this holds for $`u=0`$ and fails for $`u\ge 1`$. The statement is now a reformulation of Lemma [7.1](#lem-suitable). ∎

<a id="thm-pumptwo"></a>

> **Theorem 7.10** (Insertion of periods, orders $`2m`$)**.** Let $`b_0`$ be a suitable band of order $`2m_0`$ that is regular with six offsets, and let $`\Phi_0`$ be its pattern. Let $`q`$ be a positive multiple of 6 and $`a\ge 16`$ an integer, let $`I=[a,\,m_0-3-a]`$, and suppose that $`\Phi_0`$ satisfies (J1) and that $`I`$ has at least $`q+30`$ elements. For $`s\ge 0`$ let $`m_s=m_0+sq`$ and $`I_s=[a,\,m_s-3-a]`$, and define $`\Phi_s(z,u)`$, for $`0\le z\le m_s-1`$ and $`0\le u\le 5`$, by [(17)](#eq-phisfour) with $`m_s-3-a`$ in place of $`m_s-2-a`$. Then, for every $`s\ge 0`$, $`\Phi_s`$ is the pattern of a suitable band of order $`2m_s`$ that is regular with six offsets, of the same type as $`b_0`$.

*Proof.* We follow the proof of Theorem [7.6](#thm-pumpfour) and indicate the changes. As $`q`$ is a multiple of 6, the integer $`m_s`$ is odd, it is not divisible by 3 and $`m_s\equiv m_0\pmod 3`$; in each case of the definition of $`\Phi_s`$ the column $`z_0`$ at which $`\Phi_0`$ is evaluated satisfies $`z_0\equiv z\pmod 3`$. Hence $`z+m_su`$ is a multiple of 3 if and only if $`z_0+m_0u`$ is: $`(z,u)`$ is a site for $`m_s`$ if and only if $`(z_0,u)`$ is a site for $`m_0`$. The empty sites $`(0,0)`$ and $`(m_s-3,5)`$ are read at $`(0,0)`$ and $`(m_0-3,5)`$, and $`I`$ contains neither 0 nor $`m_0-3`$.

Step 1 is unchanged, with $`m_0-3-a`$ in place of $`m_0-2-a`$ in [(19)](#eq-f2). Step 2 uses Lemma [7.8](#lem-localtwo) and $`R=30`$ in place of Lemma [7.4](#lem-localfour) and $`R=6`$; the inequalities that are needed, namely $`a+q+29\le m_0-3-a`$, $`m_s-32-a\ge a+sq`$, $`29\le m_0-3-a`$ and $`m_s-30\ge a+sq`$, follow from the hypothesis on $`I`$, and two sites that are read at the same place of $`\Phi_0`$ coincide because $`30<m_0`$. In Step 3 the four cases are $`z<a`$; $`m_s-3-a<z\le m_s-3`$; $`z\in\{m_s-2,m_s-1\}`$, where the mirror $`(2m_s-3-z,\,4-u)`$ lies in the same two columns and is read in $`\Phi_0`$ at the mirror of $`(z-sq,u)`$; and $`z\in I_s`$, where we use that $`I`$ is symmetric under $`z\mapsto m_0-3-z`$. In Step 4 the $`A`$-, $`B`$-, $`C`$- and $`D`$-sites lie in the columns $`0,\dots,15`$, which fall under the first case of the definition of $`\Phi_s`$ because $`a\ge 16`$, or in the columns $`m_s-18,\dots,m_s-1`$, which fall under the second one because $`m_s-3-a\le m_s-19`$; the conditions that define them, and those that define the high and the low sites, only involve $`z`$ or $`m-z`$, $`u`$ and the value of the pattern. ∎

<a id="sec-bandbases"></a>

## 7.4. Base bands and proof of
Theorems [1.5](01-introduction.md#thm-even) and [1.7](01-introduction.md#thm-six)

For a given order, the existence of a suitable band of one of the two kinds whose pattern has period $`q`$ on a prescribed interval is again a propositional satisfiability problem, which we solved with Z3 \[[37](references.md#ref-deMouraBjorner2008)\]; the conditions of Lemma [7.1](#lem-suitable) simply forbid some values of $`b(i)`$. For the bands of slope $`1/3`$ and $`q=6`$ the answer is immediate. For the bands with six offsets and $`q=12`$ it took between one and seven minutes. The eight bands used below are listed in [Appendix E](appendix-e-base-bands.md#app-evenbases), and their parameters are given in Table [5](#tab-bandbases).

<a id="tab-bandbases"></a>

**Table 5.** The eight base bands of [Appendix E](appendix-e-base-bands.md#app-evenbases): order, kind, type, period $`q`$, smallest admissible value of $`a`$ for which the pattern has period $`q`$ on the interval $`I`$, number of elements of $`I`$ and lower bound required by Theorem [7.6](#thm-pumpfour) or [7.10](#thm-pumptwo). The last column describes the orders for which these theorems give a suitable band.

| order | kind | type | $`q`$ | $`a`$ | $`I`$ | $`\vert I\vert `$ | $`q+R`$ | orders obtained |
|--:|:--|:-:|--:|--:|:-:|--:|--:|:--|
| $`76=4\cdot 19`$ | slope $`1/3`$ | I | 6 | 3 | $`[3,14]`$ | 12 | 12 | $`4m`$, $`m\equiv 1 \pmod{6}`$ |
| $`88=4\cdot 22`$ | slope $`1/3`$ | I | 6 | 3 | $`[3,17]`$ | 15 | 12 | $`4m`$, $`m\equiv 4 \pmod{6}`$ |
| $`92=4\cdot 23`$ | slope $`1/3`$ | I | 6 | 3 | $`[3,18]`$ | 16 | 12 | $`4m`$, $`m\equiv 5 \pmod{6}`$ |
| $`104=4\cdot 26`$ | slope $`1/3`$ | I | 6 | 5 | $`[5,19]`$ | 15 | 12 | $`4m`$, $`m\equiv 2 \pmod{6}`$ |
| $`166=2\cdot 83`$ | six offsets | I | 12 | 19 | $`[19,61]`$ | 43 | 42 | $`2m`$, $`m\equiv 11 \pmod{12}`$ |
| $`170=2\cdot 85`$ | six offsets | I | 12 | 16 | $`[16,66]`$ | 51 | 42 | $`2m`$, $`m\equiv 1 \pmod{12}`$ |
| $`178=2\cdot 89`$ | six offsets | II | 12 | 17 | $`[17,69]`$ | 53 | 42 | $`2m`$, $`m\equiv 5 \pmod{12}`$ |
| $`182=2\cdot 91`$ | six offsets | I | 12 | 19 | $`[19,69]`$ | 51 | 42 | $`2m`$, $`m\equiv 7 \pmod{12}`$ |

<a id="prop-bandbases"></a>

> **Proposition 7.11** (computer verification)**.** Each of the four bands of the first part of [Appendix E](appendix-e-base-bands.md#app-evenbases) is a suitable band that is regular of slope $`1/3`$, of the type indicated in Table [5](#tab-bandbases), and satisfies the hypotheses of Theorem [7.6](#thm-pumpfour) with $`q=6`$ and the value of $`a`$ given in this table. Each of the four bands of the second part of [Appendix E](appendix-e-base-bands.md#app-evenbases) is a suitable band that is regular with six offsets, of the type indicated in Table [5](#tab-bandbases), and satisfies the hypotheses of Theorem [7.10](#thm-pumptwo) with $`q=12`$ and the value of $`a`$ given in this table.

*Proof of Theorem [1.5](01-introduction.md#thm-even).* Let $`n\ge 20`$ be an even integer not divisible by 3. We show that there is a suitable band of order $`n`$; Proposition [6.3](06-even-orders.md#prop-even) then gives the colouring.

Suppose first that $`n=4m`$. Then $`m\ge 5`$ is not divisible by 3, and its residue modulo 6 is that of exactly one of the integers $`m_0\in\{19,26,22,23\}`$ of Table [5](#tab-bandbases). If $`m\ge m_0`$, then $`m=m_0+6s`$ with $`s\ge 0`$, and Proposition [7.11](#prop-bandbases) and Theorem [7.6](#thm-pumpfour) with $`q=6`$ give the band. Otherwise $`m\in\{5,7,8,10,11,13,14,16,17,20\}`$.

Suppose now that $`n=2m`$ with $`m`$ odd. Then $`m\ge 11`$ is not divisible by 3, and its residue modulo 12 is that of exactly one of the integers $`m_0\in\{85,89,91,83\}`$ of Table [5](#tab-bandbases). If $`m\ge m_0`$, then $`m=m_0+12s`$ with $`s\ge 0`$, and Proposition [7.11](#prop-bandbases) and Theorem [7.10](#thm-pumptwo) with $`q=12`$ give the band. Otherwise $`m\le 79`$.

In the remaining cases $`n`$ is one of the 34 orders of [Appendix B](appendix-b-bands-for-even-orders.md#app-even), and the band is given by Proposition [6.4](06-even-orders.md#prop-evensmall). ∎

*Proof of Corollary [1.6](01-introduction.md#cor-all).* Let $`n\ge 11`$ be an integer that is not a multiple of 6. If $`n`$ is odd, then $`\chi(Q_n)=n`$ by Corollary [1.4](01-introduction.md#cor-odd). If $`n`$ is even, then it is not divisible by 3; for $`n\in\{14,16\}`$ the equality is known by [(1)](01-introduction.md#eq-known), and for $`n\ge 20`$ it is given by Theorem [1.5](01-introduction.md#thm-even). ∎

*Proof of Theorem [1.7](01-introduction.md#thm-six) and of Corollary [1.8](01-introduction.md#cor-range).* Assertion (a) is Proposition [7.2](#prop-six). For the orders of [Appendix C](appendix-c-maps-for-multiples-of-6.md#app-36) an $`n`$-colouring is given by Propositions [6.5](06-even-orders.md#prop-tworows) and [6.7](06-even-orders.md#prop-sixbands), and for the orders 354, 366, 378, 390, 402, 414, 426, 438, 462, 474, 498, 510, 534, 546, 576 of [Appendix F](appendix-f-base-maps-for-multiples-of-6.md#app-sixbases) by Proposition [6.5](06-even-orders.md#prop-tworows) and by Proposition [8.7](08-multiples-of-6.md#prop-sixbases) or [8.8](08-multiples-of-6.md#prop-sixevenbases).

Every other multiple of 6 between 36 and 576 (156, 180, 198, 204, 210, 228, 234, 240, 252, 264, 270, 276, 294, 300, 306, 312, 330, 336, 342, 348, 360, 372, 396, 408, 420, 444, 450, 456, 468, 480, 492, 504, 516, 522, 528, 540, 552, 558, 564, 570) is of the form $`n'p`$, where $`n'\ge 12`$ is a smaller multiple of 6 and $`\gcd(p,6)=1`$, and Theorem [1.1](01-introduction.md#thm-product) applies because $`\chi(Q_{n'})=n'`$.

This proves (b). The corollary follows from (b), from Corollary [1.6](01-introduction.md#cor-all) and from the equality $`\chi(Q_n)=n`$ for $`n\in\{12,18,24,30\}`$ \[[21](references.md#ref-Vasquez2006), [24](references.md#ref-VasquezVimont2018)\]. ∎

Theorem [1.5](01-introduction.md#thm-even), Proposition [7.2](#prop-six) and Table [4](06-even-orders.md#tab-even) determine the even orders $`n\ge 12`$ for which a suitable band exists: they are the even integers $`n\ge 20`$ not divisible by 3. Indeed there is none for $`n=12`$ and $`n=18`$ by Proposition [7.2](#prop-six), and none for $`n=14`$ and $`n=16`$ by Table [4](06-even-orders.md#tab-even).

As in Section [5.4](05-sequences-of-every-order.md#sec-bases), Theorem [1.5](01-introduction.md#thm-even) depends on the computer only through Propositions [6.4](06-even-orders.md#prop-evensmall) and [7.11](#prop-bandbases). As a safeguard against an error in the proof of Lemma [7.1](#lem-suitable) or of Theorems [7.6](#thm-pumpfour) and [7.10](#thm-pumptwo), we also constructed the band $`b_s`$ for each of the 627 orders $`n\le2000`$ obtained from Table [5](#tab-bandbases), and checked directly, on the definition, that it is a band and that it is suitable; for the 94 of them with $`n\le400`$, the colouring of Proposition [6.3](06-even-orders.md#prop-even) was moreover expanded and verified cell by cell. Finally, the criterion of Lemma [7.1](#lem-suitable) was compared with the definition on all the bands of the appendices, on the bands $`b_s`$ above, on all the bands of order $`n\le 20`$ and on several hundred regular bands that are not suitable; the two always agree, and on the regular bands they agree with the criteria of Lemmas [7.5](#lem-patternfour) and [7.9](#lem-patterntwo).

<a id="sec-remarks7"></a>

## 7.5. Remarks

**Coordinates.** In Section [5.1](05-sequences-of-every-order.md#sec-regular) a row $`i`$ is located by the residues of $`3i`$ modulo $`m`$ and of $`i`$ modulo 3, and the position on the board of the rows that matter depends on the residue of $`m`$ modulo 9 (Lemma [5.5](05-sequences-of-every-order.md#lem-third)). Here a row is located by the quotient and the remainder of the division of $`2i`$, or $`3i`$, by $`m`$. With these coordinates nothing depends on the order except the position of the seam, and Theorems [7.6](#thm-pumpfour) and [7.10](#thm-pumptwo) have no congruence condition other than those that preserve the form of the order.

**Periods.** The eight base bands of Table [5](#tab-bandbases) are the smallest possible ones for the periods that we use. For the bands of slope $`1/3`$, the hypotheses of Theorem [7.6](#thm-pumpfour) with $`q=6`$ require $`m_0\ge 19`$, and the solver shows that no band satisfies them for $`m_0=20`$; this is why the base band of the class of 2 modulo 6 has order 104, and why the order 80 is in [Appendix B](appendix-b-bands-for-even-orders.md#app-even). For the bands with six offsets, the hypotheses of Theorem [7.10](#thm-pumptwo) with $`q=12`$ require $`m_0\ge 77`$, and the solver shows that no band satisfies them for $`m_0\in\{77,79\}`$, with $`q=12`$ or with $`q=6`$; this is why the base bands of the classes of 5 and 7 modulo 12 have orders 178 and 182. For the slope $`1/3`$ the period $`q=2`$ is possible for some orders: for $`17\le m\le 37`$ the solver finds a band satisfying the hypotheses of Theorem [7.6](#thm-pumpfour) with $`q=2`$ when $`m\in\{29,31,35,37\}`$, and shows that there is none for the other values of $`m`$.

**Other bands.** For the orders $`2m`$ we did not find simpler bands than those of Definition [7.7](#def-six): with the slopes 2, 3, $`1/2`$ and $`1/3`$ modulo $`m`$ and the offsets $`\{-1,0\}`$ or $`\{-2,-1,0,1\}`$, the solver shows that there is no suitable band of order $`2m`$ for the odd integers $`11\le m\le 49`$ not divisible by 3, unless $`m\equiv 1\pmod{12}`$ and the slope is 2. In that case the two offsets −1 and 0 suffice: the solver finds such bands for $`m\le 49`$, the bands of orders 122 and 146 of [Appendix B](appendix-b-bands-for-even-orders.md#app-even) are of this kind, and so are the band of order 170 of Table [5](#tab-bandbases) and the bands that Theorem [7.10](#thm-pumptwo) derives from it. With two offsets and other slopes $`\lambda`$, that is, with $`b(i)\equiv\lambda\,(i-\omega(i))-1\pmod m`$ and $`\omega(i)\in\{-1,0\}`$, suitable bands exist for some orders only; the bands of [Appendix B](appendix-b-bands-for-even-orders.md#app-even) for the orders 122 ($`\lambda=2`$), 130 ($`\lambda=7`$), 134 ($`\lambda=6`$), 142 ($`\lambda=4`$), 146 ($`\lambda=2`$), 154 ($`\lambda=31`$), 158 ($`\lambda=8`$) were obtained in this way. For the orders $`4m`$, the solver also finds suitable bands that are linear of slope 3 modulo $`2m`$ with four offsets: for every odd $`m`$ with $`11\le m\le 79`$ not divisible by 3, and for every even $`m\le 80`$ not divisible by 3 such that $`m\not\equiv 4\pmod{12}`$, whereas it shows that there is none for $`m\in\{5,7,16,28\}`$ and gives no answer within five minutes for $`m\in\{40,52,64,76\}`$.

**Bands without the symmetry (B1).** Steps 1 to 4 of the proof of Proposition [7.2](#prop-six) do not use (B1), and (B1) is indeed not necessary for a colouring to be cyclic outside its first and its last row. For $`n=16`$, where no band is suitable (Table [4](06-even-orders.md#tab-even)), there are $`11\,344`$ maps $`b\colon\{1,\dots,14\}\to\mathbb{Z}_{16}`$ with $`b(1)=0`$ such that $`b`$, $`\delta_b`$ and $`\sigma_b`$ are injective, and for 8 of them the rows 0 and 15 can be completed into a 16-colouring of $`Q_{16}`$. For $`n\le 14`$ there is none, and for $`n=18`$ there is none among the $`123\,984`$ such maps, in accordance with Proposition [7.2](#prop-six). We have not studied these colourings further.
