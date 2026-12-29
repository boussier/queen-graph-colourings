<a id="sec-infinite"></a>

# 5. Admissible sequences of every order

The admissible sequences of [Appendix A](appendix-a-sequences-of-small-order.md#app-odd) were found one at a time, and as sequences of integers they show no visible regularity: for $`n=21`$, 27 and 33, the successive differences $`a(i+1)-a(i)`$, $`0\le i<(n-1)/2`$, of an admissible sequence always form at least 9, 9 and 12 maximal constant runs, out of 10, 13 and 16 differences, so that no description by a few arithmetic progressions is possible. A structure appears, however, when the values are reduced modulo $`m`$. Among the $`1\,504`$ admissible sequences of order 33, exactly two have the property that, for every row $`i`$,

```math
a(i)\equiv -2\,\bigl(i-\omega(i)\bigr)+4 \pmod{11} \qquad\text{with }\omega(i)\in\{-1,0,1\}.
```

In this section we study the sequences of this kind. We show that their admissibility is expressed by conditions that are local in a suitable coordinate, so that a sequence whose description is periodic away from the first and the last rows can be lengthened by inserting periods. The coordinate depends on whether 3 divides $`m`$: Sections [5.1](#sec-regular) and [5.2](#sec-pump) treat the integers $`m`$ that are coprime to 3, and Section [5.3](#sec-nine) the multiples of 3, for which the argument is simpler. Theorem [1.3](01-introduction.md#thm-infinite) then follows from the existence of eight suitable sequences, of orders between 99 and 183, which were found by computer.

Throughout this section $`n=3m`$, where $`m\ge 7`$ is odd, and we put

```math
c_0=\frac{m-3}{2}\qquad\text{and}\qquad c_1=c_0+2m ,
```

so that (A1) prescribes $`a(0)=c_0`$ and $`a(1)=c_1`$, and $`2c_0+3=m`$.

<a id="def-regular"></a>

> **Definition 5.1.** A map $`a\colon\mathbb{Z}_n\to\mathbb{Z}_n`$ is *regular* if for every row $`i`$ there is an integer $`\omega(i)\in\{-1,0,1\}`$, the *offset* of row $`i`$, such that
>
> <a id="eq-regular"></a>
>
> ```math
> a(i)\equiv -2\,\bigl(i-\omega(i)\bigr)+c_0 \pmod m . \tag{3}
> ```

The offset is unique, because the integers −2, 0 and 2 are distinct modulo $`m`$. A regular map thus leaves nine candidate values for each row: three offsets and, for each of them, three elements of $`\mathbb{Z}_n`$ with the same residue modulo $`m`$. If $`i`$ and $`i'`$ are two rows with offsets $`\omega`$ and $`\omega'`$, and $`d=\omega-\omega'`$, then [(3)](#eq-regular) gives

<a id="eq-diff"></a>

```math
\begin{aligned} a(i)-a(i')&\equiv -2\,(i-i')+2d,\\ \delta_a(i)-\delta_a(i')&\equiv -3\,(i-i')+2d,\\ \sigma_a(i)-\sigma_a(i')&\equiv -(i-i')+2d \end{aligned} \qquad\pmod m . \tag{4}
```

<a id="rem-slopes"></a>

> **Remark 5.2.** The slope −2 and the three offsets are essentially imposed by condition (A1). Indeed, let $`a`$ be an admissible sequence and $`\lambda`$ an integer such that $`a(i)-\lambda i`$ takes at most three values modulo $`m`$. By (A1) and Lemma [3.2](03-odd-multiples-of-3.md#lem-forced), $`a(0)\equiv a(1)\equiv c_0`$ and $`a(n-2)\equiv a(n-1)\equiv c_0+2 \pmod m`$, so the residues of $`a(i)-\lambda i`$ for $`i=0,1,n-2,n-1`$ are $`c_0`$, $`c_0-\lambda`$, $`c_0+2+2\lambda`$ and $`c_0+2+\lambda`$. Two of these four residues coincide, which means that $`\lambda\equiv 0`$, $`\lambda\equiv -1`$, $`\lambda\equiv -2`$ or $`3\lambda\equiv -2\pmod m`$. If $`\lambda\equiv 0`$ then $`a`$ takes at most nine values, and if $`\lambda\equiv -1`$ then $`\sigma_a`$ takes at most nine values; both are impossible since $`n\ge 21`$. If $`\lambda\equiv -2`$ the four residues are $`c_0`$ and $`c_0\pm 2`$, and $`a`$ is regular. The remaining case $`3\lambda\equiv -2`$, which requires $`\gcd(m,3)=1`$, leads to a similar theory when moreover $`5\nmid m`$; we do not need it.

<a id="sec-regular"></a>

## 5.1. Patterns when $`m`$ is coprime to 3

In this subsection and the next one, $`m`$ is coprime to 3, hence to 6. By the Chinese remainder theorem, an element of $`\mathbb{Z}_n`$ is then determined by its residues modulo $`m`$ and modulo 3. The *site* of a row $`i`$ is the pair

```math
(z,r)=(3i\bmod m,\ i\bmod 3)\in\mathbb{Z}_m\times\mathbb{Z}_3 ;
```

rows and sites are in one-to-one correspondence. The *pattern* of a regular map $`a`$ is the map $`\Phi\colon\mathbb{Z}_m\times\mathbb{Z}_3\to\{-1,0,1\}\times\mathbb{Z}_3`$ defined by

```math
\Phi(z,r)=\bigl(\omega(i),\ a(i)\bmod 3\bigr),\qquad\text{where $i$ is the row with site $(z,r)$.}
```

A regular map is determined by its pattern, and every map from $`\mathbb{Z}_m\times\mathbb{Z}_3`$ to $`\{-1,0,1\}\times\mathbb{Z}_3`$ is the pattern of exactly one regular map.

<a id="lem-local"></a>

> **Lemma 5.3** (Collisions are local)**.** Let $`a`$ be a regular map with pattern $`\Phi`$. Let $`i\ne i'`$ be two rows, with sites $`(z,r)`$ and $`(z',r')`$, let $`(\omega,\alpha)=\Phi(z,r)`$ and $`(\omega',\alpha')=\Phi(z',r')`$, and put $`d=\omega-\omega'`$. Then
>
> ```math
> \begin{aligned} a(i)=a(i') &\iff z-z'\equiv 3d \pmod m \ \text{ and }\ \alpha=\alpha', \\ \delta_a(i)=\delta_a(i') &\iff z-z'\equiv 2d \pmod m \ \text{ and }\ \alpha-r=\alpha'-r', \\ \sigma_a(i)=\sigma_a(i') &\iff z-z'\equiv 6d \pmod m \ \text{ and }\ \alpha+r=\alpha'+r', \end{aligned}
> ```
>
> where the equalities between $`\alpha,\alpha',r,r'`$ are in $`\mathbb{Z}_3`$.

*Proof.* Modulo 3 we have $`a(i)\equiv\alpha`$ and $`i\equiv r`$, which gives the conditions in $`\mathbb{Z}_3`$. Modulo $`m`$, since 2 and 3 are invertible, the three differences of [(4)](#eq-diff) vanish if and only if $`3(i-i')`$ is congruent to $`3d`$, to $`2d`$ and to $`6d`$ respectively, and $`3(i-i')\equiv z-z'`$. ∎

We say that two distinct sites are in *$`a`$-collision*, in *$`\delta`$-collision* or in *$`\sigma`$-collision* for $`\Phi`$ when the corresponding condition on the right-hand side holds. Since $`|d|\le 2`$, the first coordinates of two sites in collision differ, modulo $`m`$, by an integer of absolute value at most $`R=12`$. This is the purpose of the factor 3 in the definition of $`z`$: two rows with $`\delta_a(i)=\delta_a(i')`$ satisfy $`3(i-i')\equiv 2d\pmod m`$ and are in general far apart, whereas in the coordinate $`z`$ all constraints between rows have a bounded range, which does not depend on $`m`$.

<a id="lem-pattern"></a>

> **Lemma 5.4.** A regular map $`a`$ with pattern $`\Phi`$ is an admissible sequence if and only if the following six conditions hold.
>
> - **(P1)** $`\Phi(0,0)=(0,\,-m\bmod 3)`$ and $`\Phi(3,1)=(1,\,m\bmod 3)`$.
> - **(P2)** $`\Phi(-3-z,\,2-r)=(-\omega,\,2-\alpha)`$ for every site $`(z,r)`$, where $`(\omega,\alpha)=\Phi(z,r)`$.
> - **(P3)** No two sites are in $`a`$-collision or in $`\delta`$-collision.
> - **(P4)** Two sites in $`\sigma`$-collision form one of the pairs $`\{(0,0),(-6,1)\}`$ and $`\{(3,1),(-3,2)\}`$.
> - **(P5)** There is no site $`(z,r)`$, with $`\Phi(z,r)=(\omega,\alpha)`$, such that $`z\equiv 6\omega-3 \pmod m`$ and $`\alpha+r\equiv 1-m\pmod 3`$.
> - **(P6)** Let $`(z,r)`$ be a site, $`(\omega,\alpha)=\Phi(z,r)`$, and let $`i`$ be its row. If $`z\equiv 2\omega\pmod m`$ and $`\alpha-r\equiv m\pmod 3`$, then $`i\ge 2m+1`$. If $`z\equiv 2\omega+1\pmod m`$ and $`\alpha-r\equiv -m-1\pmod 3`$, then $`i\ge 2m+2`$.

*Proof.* The sites of the rows 0, 1, $`n-2`$ and $`n-1`$ are $`(0,0)`$, $`(3,1)`$, $`(-6,1)`$ and $`(-3,2)`$, and if $`(z,r)`$ is the site of row $`i`$ then $`(-3-z,\,2-r)`$ is the site of row $`n-1-i`$. Recall that $`c_0\equiv -m`$ and $`c_1\equiv m\pmod 3`$.

*Condition (A1).* By [(3)](#eq-regular), $`a(0)\equiv 2\omega(0)+c_0`$ and $`a(1)\equiv -2+2\omega(1)+c_0 \pmod m`$. Hence $`a(0)=c_0`$ if and only if $`\omega(0)=0`$ and $`a(0)\equiv -m\pmod 3`$, and $`a(1)=c_1`$ if and only if $`\omega(1)=1`$ and $`a(1)\equiv m\pmod 3`$. This is (P1). Let $`\omega=\omega(i)`$ and $`\omega'=\omega(n-1-i)`$. Modulo $`m`$ we have $`a(n-1-i)\equiv 2+2i+2\omega'+c_0`$ and $`n-1-a(i)\equiv -1+2i-2\omega-c_0`$, and the difference of these two integers is $`2(\omega+\omega')+2c_0+3\equiv 2(\omega+\omega')`$. Hence the relation $`a(n-1-i)=n-1-a(i)`$ holds modulo $`m`$ if and only if $`\omega'=-\omega`$, and modulo 3 it reads $`a(n-1-i)\equiv 2-a(i)`$. This is (P2).

*Condition (A2).* By Lemma [5.3](#lem-local), $`a`$ and $`\delta_a`$ are injective if and only if (P3) holds.

*Condition (A3).* Assume that (A1) holds. By Lemma [3.2](03-odd-multiples-of-3.md#lem-forced), $`\sigma_a`$ takes the same value on the rows 0 and $`n-2`$, and on the rows 1 and $`n-1`$. Hence $`\sigma_a`$ is injective on $`\{0,\dots,n-3\}`$ if and only if there is no other pair of rows on which it takes the same value (a coincidence involving row $`n-2`$ or row $`n-1`$ yields one involving row 0 or row 1), which is (P4) by Lemma [5.3](#lem-local). Moreover (A1) gives $`\sigma_a(n-1-i)=-2-\sigma_a(i)`$ for every $`i`$, and $`-2-c_1=c_0+1`$ in $`\mathbb{Z}_n`$ because $`2c_0+3+2m=n`$; thus $`\sigma_a`$ takes the value $`a(1)=c_1`$ if and only if it takes the value $`a(0)+1=c_0+1`$. Therefore (A3) holds if and only if (P4) holds and there is no row $`i`$ with $`\sigma_a(i)=c_0+1`$. Modulo $`m`$ this equation reads $`-i+2\omega(i)\equiv 1`$, that is, $`z\equiv 6\omega(i)-3`$; modulo 3 it reads $`\alpha+r\equiv 1-m`$. This is (P5).

*Condition (A4).* Modulo $`m`$ the equation $`\delta_a(i)=c_1`$ reads $`-3i+2\omega(i)\equiv 0`$, that is, $`z\equiv 2\omega(i)`$, and modulo 3 it reads $`\alpha-r\equiv m`$. Similarly $`\delta_a(i)=c_0-1`$ reads $`z\equiv 2\omega(i)+1`$ and $`\alpha-r\equiv -m-1`$. Hence, when $`\delta_a`$ is a bijection, (P6) is a restatement of (A4). ∎

Condition (P6) is the only one that involves the rows themselves, and not only their sites. If the row of a site $`(z,r)`$ is written $`i=y+vm`$ with $`0\le y<m`$ and $`v\in\{0,1,2\}`$, then $`i\ge 2m+1`$ means that $`v=2`$ and $`y\ge 1`$, and $`i\ge 2m+2`$ means that $`v=2`$ and $`y\ge 2`$.

<a id="lem-third"></a>

> **Lemma 5.5.** Let $`t`$ be an integer and $`r\in\mathbb{Z}_3`$. For $`m>|t|+3`$, write the row of the site $`(t\bmod m,\,r)`$ as $`i=y+vm`$ with $`0\le y<m`$ and $`v\in\{0,1,2\}`$. Then $`v`$ depends only on $`t`$, on $`r`$ and on the residue of $`m`$ modulo 9. Moreover $`y=0`$ if and only if $`t=0`$, and $`y=1`$ if and only if $`t=3`$.

*Proof.* By definition of the site, $`3y\equiv t\pmod m`$, so $`y=(t+jm)/3`$, where $`j`$ is the unique integer such that 3 divides $`t+jm`$ and $`0\le t+jm<3m`$. One has $`0\le j\le 2`$ if $`t\ge 0`$ and $`1\le j\le 3`$ if $`t<0`$, and in both cases $`j`$ is determined by $`t`$ and by the residue of $`m`$ modulo 3. The residue of $`y`$ modulo 3 is then determined by that of $`t+jm`$ modulo 9, and $`v`$ is determined by the congruence $`y+vm\equiv r\pmod 3`$. The last assertion holds because $`y=0`$ and $`y=1`$ mean $`t\equiv 0`$ and $`t\equiv 3\pmod m`$ respectively. ∎

<a id="sec-pump"></a>

## 5.2. Insertion of periods

By Lemma [5.4](#lem-pattern), the rows 0, 1, $`n-2`$ and $`n-1`$, which are responsible for the exceptional features of an admissible sequence, have their sites at $`z\in\{0,3,-6,-3\}`$, and all the sites mentioned in (P1), (P5) and (P6) have a first coordinate close to 0. Far from $`z=0`$, that is, around the fixed point $`(m-3)/2`$ of the symmetry $`z\mapsto-3-z`$ of (P2), an admissible pattern only has to avoid collisions, and these are local. This makes it possible to insert periods into a pattern that is periodic there. In the following statement $`\mathbb{Z}_{m_0}`$ is identified with $`\{0,1,\dots,m_0-1\}`$, and intervals are intervals of integers.

<a id="thm-pump"></a>

> **Theorem 5.6** (Insertion of periods)**.** Let $`a_0`$ be a regular admissible sequence of order $`3m_0`$, where $`\gcd(m_0,6)=1`$, let $`\Phi_0`$ be its pattern, let $`z^*=(m_0-3)/2`$, and let $`q`$ be a positive multiple of 18. Suppose that there is an integer $`\ell\ge 0`$ such that the interval $`M=[z^*-\ell,\,z^*+\ell]`$ has the following properties, where $`R=12`$:
>
> - **(H1)** $`\Phi_0(z+q,r)=\Phi_0(z,r)`$ for every $`r\in\mathbb{Z}_3`$ whenever $`z`$ and $`z+q`$ belong to $`M`$;
> - **(H2)** $`2\ell+1\ge q+R`$;
> - **(H3)** $`z^*-\ell>3`$.
>
> For an integer $`s\ge 0`$ let $`m_s=m_0+sq`$, and define $`\Phi_s\colon\{0,\dots,m_s-1\}\times\mathbb{Z}_3\to\{-1,0,1\}\times\mathbb{Z}_3`$ by
>
> <a id="eq-phis"></a>
>
> ```math
> \Phi_s(z,r)= \begin{cases} \Phi_0(z,r) & \text{if } z\le z^*,\\ \Phi_0(z-sq,\,r) & \text{if } z\ge z^*+sq,\\ \Phi_0(z-jq,\,r) & \text{if } z^*<z<z^*+sq, \end{cases} \tag{5}
> ```
>
> where, in the third case, $`j`$ is an integer such that $`z-jq\in M`$. Then, for every $`s\ge 0`$, the regular map $`a_s`$ with pattern $`\Phi_s`$ is an admissible sequence of order $`3m_s`$.

By (H2) the interval $`M`$ contains $`q`$ consecutive integers, so an integer $`j`$ as in the third case exists, and by (H1) the value $`\Phi_0(z-jq,r)`$ does not depend on its choice. Figure [3](#fig-pattern) shows an example.

<a id="fig-pattern"></a>

<p align="center"><img src="figures/fig-pattern.svg" width="900" alt="fig-pattern"></p>

**Figure 3.** Insertion of periods. Top: the pattern $`\Phi_0`$ of the base sequence of order 141 ($`m_0=47`$, see [Appendix D](appendix-d-base-sequences.md#app-bases)). Bottom: the pattern $`\Phi_{1}`$ of the admissible sequence of order 195 obtained from it by Theorem [5.6](#thm-pump) with $`q=18`$ and $`s=1`$. Each column corresponds to a value of $`z`$ and each row to a value of $`r\in\{0,1,2\}`$; for the site $`(z,r)`$ with $`\Phi(z,r)=(\omega,\alpha)`$, the upper array shows $`\omega\in\{-1,0,1\}`$ and the lower array shows $`\alpha\in\{0,1,2\}`$, the three values being represented in this order by white, grey and black. The frames delimit the intervals $`M=[4,40]`$ and $`M_{1}=[4,58]`$, on which the patterns have period 18. Outside the frames the two patterns coincide, the columns being counted from the left end on the left of the frame and from the right end on its right. The figure was typeset directly from the sequences.

*Proof of Theorem [5.6](#thm-pump).* Since $`q`$ is a multiple of 18, the integer $`m_s`$ is coprime to 6 and $`m_s\equiv m_0\pmod 9`$. By Lemma [5.4](#lem-pattern) we have to show that $`\Phi_s`$ satisfies (P1)–(P6), knowing that $`\Phi_0`$ does. We shall use the following consequences of (H2) and (H3):

<a id="eq-bounds"></a>

```math
z^*\ge\ell+4,\qquad 2\ell\ge R,\qquad m_0=2z^*+3>2\ell+9\ge q+R+8>2R . \tag{6}
```

Let $`M_s=[z^*-\ell,\ z^*+\ell+sq]`$, so that $`M_0=M`$.

*Step 1: three descriptions of $`\Phi_s`$.* For $`u\in\mathbb{Z}_q`$ let $`\Pi(u,r)`$ be the common value of $`\Phi_0(z,r)`$ for the integers $`z\in M`$ with $`z\equiv u\pmod q`$; it is well defined by (H1), and it is defined for every $`u`$ since $`M`$ contains $`q`$ consecutive integers. We claim that

<a id="eq-d1"></a>
<a id="eq-d2"></a>
<a id="eq-d3"></a>

```math
\begin{align} \Phi_s(z,r)&=\Pi(z\bmod q,\,r) &&\text{for } z\in M_s, \tag{7} \\ \Phi_s(z,r)&=\Phi_0(z,r) &&\text{for } 0\le z\le z^*+\ell, \tag{8} \\ \Phi_s(z,r)&=\Phi_0(z-sq,\,r) &&\text{for } z^*-\ell+sq\le z\le m_s-1. \tag{9} \end{align}
```

For [(7)](#eq-d1), observe that if $`z\in M_s`$ then, in each of the three cases of [(5)](#eq-phis), the first argument of $`\Phi_0`$ is an element of $`M`$ congruent to $`z`$ modulo $`q`$. Next, [(8)](#eq-d2) holds by definition for $`z\le z^*`$, and for $`z^*<z\le z^*+\ell`$ it follows from [(7)](#eq-d1), because then $`z\in M\cap M_s`$. Similarly [(9)](#eq-d3) holds by definition for $`z\ge z^*+sq`$, and for $`z^*-\ell+sq\le z<z^*+sq`$ it follows from [(7)](#eq-d1), because then $`z\in M_s`$ and $`z-sq\in M`$.

*Step 2: windows.* A *window* is a set $`I=\{x\bmod m_s : x_0\le x\le x_0+w\}\subseteq\mathbb{Z}_{m_s}`$, where $`x_0`$ and $`w`$ are integers with $`0\le x_0\le m_s-1`$ and $`0\le w\le R`$; by [(6)](#eq-bounds) its $`w+1`$ elements are distinct. We claim that for every window there is an integer $`t_0`$ such that the map

```math
\tau\colon I\to\mathbb{Z}_{m_0},\qquad \tau(x\bmod m_s)=(x-x_0+t_0)\bmod m_0\quad(x_0\le x\le x_0+w),
```

has the following two properties, in which the elements of $`\mathbb{Z}_{m_s}`$ and $`\mathbb{Z}_{m_0}`$ are identified with their least non-negative representatives:

- **(a)** $`\Phi_s(z,r)=\Phi_0(\tau(z),r)`$ for all $`z\in I`$ and $`r\in\mathbb{Z}_3`$;
- **(b)** either $`\tau(I)\subseteq M`$, or every $`z\in I`$ satisfies one of the following: $`\tau(z)=z`$ and $`z\le z^*+\ell`$; $`\tau(z)=z-sq`$ and $`z\ge z^*-\ell+sq`$.

We distinguish three cases. If $`x_0\ge z^*-\ell`$ and $`x_0+w\le z^*+\ell+sq`$, then $`I\subseteq M_s`$. Let $`j`$ be the integer such that $`z^*-\ell\le x_0-jq\le z^*-\ell+q-1`$, and let $`t_0=x_0-jq`$. Then $`\tau(z)=z-jq`$ on $`I`$, and $`\tau(I)\subseteq[z^*-\ell,\ z^*-\ell+q-1+R]\subseteq M`$ by (H2), so that (a) follows from [(7)](#eq-d1). If $`x_0<z^*-\ell`$, then $`x_0+w\le z^*-\ell-1+R\le z^*+\ell`$ by [(6)](#eq-bounds); we take $`t_0=x_0`$, so that $`\tau(z)=z`$ on $`I`$, and (a) follows from [(8)](#eq-d2). In the remaining case, $`x_0\ge z^*-\ell`$ and $`x_0+w>z^*+\ell+sq`$, hence $`x_0>z^*+\ell+sq-R\ge z^*-\ell+sq`$ by [(6)](#eq-bounds); we take $`t_0=x_0-sq`$. For $`x\le m_s-1`$ the element $`z=x`$ of $`I`$ satisfies $`z\ge z^*-\ell+sq`$ and $`\tau(z)=z-sq`$, so (a) holds by [(9)](#eq-d3); for $`x\ge m_s`$ the element $`z=x-m_s`$ satisfies $`z\le R-1\le z^*+\ell`$ and $`\tau(z)=x-sq-m_0=z`$, so (a) holds by [(8)](#eq-d2).

*Step 3: (P3) and (P4).* Let $`(z,r)\ne(z',r')`$ be two sites in $`a`$-, $`\delta`$- or $`\sigma`$-collision for $`\Phi_s`$, with values $`(\omega,\alpha)`$ and $`(\omega',\alpha')`$. Thus $`z-z'\equiv D\pmod{m_s}`$, where $`D`$ is $`3(\omega-\omega')`$, $`2(\omega-\omega')`$ or $`6(\omega-\omega')`$, and $`|D|\le R`$. Exchanging the two sites if necessary, we may assume that $`D\ge 0`$; then $`z'`$ and $`z`$ are the first and the last element of the window $`I`$ with $`x_0=z'`$ and $`w=D`$. Let $`\tau`$ be as in Step 2. By (a), the sites $`(\tau(z),r)`$ and $`(\tau(z'),r')`$ have the values $`(\omega,\alpha)`$ and $`(\omega',\alpha')`$ under $`\Phi_0`$, and $`\tau(z)-\tau(z')\equiv D\pmod{m_0}`$ by the definition of $`\tau`$. These two sites are distinct: otherwise $`r=r'`$ and $`m_0`$ divides $`D`$, hence $`D=0`$ because $`R<m_0`$, and $`z=z'`$. So they are in collision of the same type for $`\Phi_0`$.

As $`\Phi_0`$ satisfies (P3), the collision is a $`\sigma`$-collision; this proves (P3) for $`\Phi_s`$. By (P4) for $`\Phi_0`$, the pair $`\{(\tau(z),r),(\tau(z'),r')\}`$ is $`\{(0,0),(m_0-6,1)\}`$ or $`\{(3,1),(m_0-3,2)\}`$. Neither 0 nor 3 belongs to $`M`$ by (H3), so the second alternative of (b) holds. Now (H3) shows that an element $`z\in I`$ with $`\tau(z)=z-sq`$ satisfies $`\tau(z)\ge z^*-\ell>3`$, and that an element with $`\tau(z)=z`$ satisfies $`\tau(z)\le z^*+\ell<m_0-6`$, because $`m_0-6-z^*=z^*-3`$. Consequently $`\tau(z)\in\{0,3\}`$ implies $`z=\tau(z)`$, and $`\tau(z)\in\{m_0-6,\,m_0-3\}`$ implies $`z=\tau(z)+sq`$. Therefore $`\{(z,r),(z',r')\}`$ is one of the pairs $`\{(0,0),(m_s-6,1)\}`$ and $`\{(3,1),(m_s-3,2)\}`$, which is (P4) for $`\Phi_s`$.

*Step 4: (P1).* Since $`3<z^*`$, we have $`\Phi_s(0,0)=\Phi_0(0,0)`$ and $`\Phi_s(3,1)=\Phi_0(3,1)`$, and $`m_s\equiv m_0\pmod 3`$.

*Step 5: (P2).* Let $`\iota`$ denote the involution $`(\omega,\alpha)\mapsto(-\omega,\,2-\alpha)`$, and for $`k\in\{0,s\}`$ let $`\rho_k(z)=(-3-z)\bmod m_k`$. We have to show that $`\Phi_s(\rho_s(z),\,2-r)=\iota(\Phi_s(z,r))`$ for all $`z`$ and $`r`$. Since $`\rho_s`$ and $`\iota`$ are involutions, if this holds for some $`z`$ and all $`r`$ then it holds for $`\rho_s(z)`$ and all $`r`$. Let $`0\le z\le z^*`$. Then $`\rho_s(z)=(m_0-3-z)+sq\ge z^*+sq`$, because $`m_0-3-z^*=z^*`$; hence

```math
\begin{aligned} \Phi_s(\rho_s(z),\,2-r)&=\Phi_0(m_0-3-z,\,2-r)=\Phi_0(\rho_0(z),\,2-r) \\ &=\iota(\Phi_0(z,r))=\iota(\Phi_s(z,r)) \end{aligned}
```

by (P2) for $`\Phi_0`$. This also settles the integers of $`[z^*+sq,\ m_s-3]`$, which are the images under $`\rho_s`$ of those of $`[0,z^*]`$. Let $`m_s-3<z\le m_s-1`$. Then $`\rho_s(z)=2m_s-3-z`$ lies in the same range, $`\Phi_s(z,r)=\Phi_0(z-sq,r)`$ and $`\Phi_s(\rho_s(z),2-r)=\Phi_0(2m_0-3-(z-sq),\,2-r)=\Phi_0(\rho_0(z-sq),\,2-r)`$, and we conclude again by (P2) for $`\Phi_0`$. Finally let $`z^*<z<z^*+sq`$. Then $`\rho_s(z)=m_s-3-z`$ satisfies the same inequalities, and both integers belong to $`M_s`$; by [(7)](#eq-d1), $`\Phi_s(z,r)=\Pi(z\bmod q,\,r)`$ and $`\Phi_s(\rho_s(z),2-r)=\Pi((m_0-3-z)\bmod q,\ 2-r)`$. Choose $`z_1\in M`$ with $`z_1\equiv z\pmod q`$. Since $`M`$ is symmetric about $`z^*`$, the integer $`\rho_0(z_1)=2z^*-z_1`$ belongs to $`M`$, and (P2) for $`\Phi_0`$ gives $`\Pi((m_0-3-z_1)\bmod q,\ 2-r)=\iota(\Pi(z_1\bmod q,\,r))`$, which is the required identity.

*Step 6: (P5) and (P6).* These two conditions only involve the sites $`(t\bmod m,\,r)`$ where $`t`$ is one of the integers $`6\omega-3`$, $`2\omega`$ and $`2\omega+1`$ with $`\omega\in\{-1,0,1\}`$. These integers satisfy $`|t|\le 9`$, whereas [(6)](#eq-bounds) and (H2) give $`z^*\ge 19`$. For such $`t`$ we have

```math
\Phi_s(t\bmod m_s,\,r)=\Phi_0(t\bmod m_0,\,r):
```

if $`t\ge 0`$ this is the first case of [(5)](#eq-phis), and if $`t<0`$ it is the second one, because $`m_s+t\ge m_s-z^*=z^*+3+sq`$. Since moreover $`m_s\equiv m_0\pmod 3`$, condition (P5) for $`\Phi_s`$ is the same as condition (P5) for $`\Phi_0`$. In the same way, the site $`(t\bmod m_s,\,r)`$ satisfies one of the two hypotheses of (P6) for $`\Phi_s`$ if and only if the site $`(t\bmod m_0,\,r)`$ satisfies the same hypothesis for $`\Phi_0`$. As $`m_s\equiv m_0\pmod 9`$, Lemma [5.5](#lem-third) shows that the rows $`y+vm_s`$ and $`y_0+v_0m_0`$ of these two sites satisfy $`v=v_0`$, and that $`y\ge 1`$ (respectively $`y\ge 2`$) holds if and only if $`y_0\ge 1`$ (respectively $`y_0\ge 2`$). By the remark preceding Lemma [5.5](#lem-third), (P6) for $`\Phi_0`$ implies (P6) for $`\Phi_s`$. ∎

**Base sequences.** For given $`m`$, $`q`$ and $`\ell`$, the existence of a regular admissible sequence of order $`3m`$ whose pattern satisfies (H1) is a propositional satisfiability problem: each row has nine candidate values, and conditions (A1)–(A4) and (H1) translate into clauses. We solved such instances with the solver Z3 \[[37](references.md#ref-deMouraBjorner2008)\]. For $`q=18`$, six sequences suffice, one for each residue of $`m`$ modulo 18; each of them was obtained in less than a second. They are listed in [Appendix D](appendix-d-base-sequences.md#app-bases), and their parameters are given in Table [2](#tab-bases).

<a id="tab-bases"></a>

**Table 2.** The six base sequences of the first part of [Appendix D](appendix-d-base-sequences.md#app-bases): order $`3m_0`$, and largest interval $`M=[z^*-\ell,z^*+\ell]`$ on which the pattern satisfies (H1) with $`q=18`$ and (H3). The last column describes the integers $`m\ge m_0`$ for which Theorem [5.6](#thm-pump) gives an admissible sequence of order $`3m`$.

| $`m_0`$ | $`3m_0`$ | $`z^*`$ | $`\ell`$ | $`M`$ | $`2\ell+1`$ | $`q+R`$ | values of $`m`$ obtained |
|--:|--:|--:|--:|:-:|--:|--:|:--|
| 47 | 141 | 22 | 18 | $`[4,40]`$ | 37 | 30 | $`m\equiv 11 \pmod{18}`$ |
| 49 | 147 | 23 | 15 | $`[8,38]`$ | 31 | 30 | $`m\equiv 13 \pmod{18}`$ |
| 53 | 159 | 25 | 20 | $`[5,45]`$ | 41 | 30 | $`m\equiv 17 \pmod{18}`$ |
| 55 | 165 | 26 | 17 | $`[9,43]`$ | 35 | 30 | $`m\equiv 1 \pmod{18}`$ |
| 59 | 177 | 28 | 20 | $`[8,48]`$ | 41 | 30 | $`m\equiv 5 \pmod{18}`$ |
| 61 | 183 | 29 | 22 | $`[7,51]`$ | 45 | 30 | $`m\equiv 7 \pmod{18}`$ |

<a id="prop-bases"></a>

> **Proposition 5.7** (computer verification)**.** Each of the six sequences of the first part of [Appendix D](appendix-d-base-sequences.md#app-bases) is an admissible sequence, is regular, and satisfies the hypotheses (H1)–(H3) of Theorem [5.6](#thm-pump) with $`q=18`$ and with the value of $`\ell`$ given in Table [2](#tab-bases).

<a id="sec-nine"></a>

## 5.3. The case where 3 divides $`m`$

In this subsection $`m=3k`$, where $`k\ge 5`$ is odd, so that $`n=9k`$. The Chinese remainder theorem no longer applies to $`\mathbb{Z}_n`$, but the situation is simpler than before. Indeed 3 now divides $`m`$, and the second congruence of [(4)](#eq-diff) shows that two rows with $`\delta_a(i)=\delta_a(i')`$ satisfy $`2d\equiv 0\pmod 3`$, hence have the same offset, and then $`i\equiv i'\pmod k`$: there is no need for the factor 3, and the rows themselves can serve as a coordinate.

Let $`a`$ be a regular map. Since $`n=3m`$, for every row $`i`$ there is a unique $`\theta(i)\in\mathbb{Z}_3`$ such that

<a id="eq-regnine"></a>

```math
a(i)=-2\,\bigl(i-\omega(i)\bigr)+c_0+\theta(i)\,m \qquad\text{in }\mathbb{Z}_n . \tag{10}
```

Every row can be written in a unique way as $`i=y+vk`$ with $`0\le y\le k-1`$ and $`0\le v\le 8`$; the pair $`(y,v)`$ is now called the *site* of row $`i`$, and the *pattern* of $`a`$ is the map $`\Phi\colon\{0,\dots,k-1\}\times\{0,\dots,8\}\to\{-1,0,1\}\times\mathbb{Z}_3`$ defined by $`\Phi(y,v)=(\omega(i),\theta(i))`$, where $`i=y+vk`$. Every such map is the pattern of exactly one regular map.

<a id="lem-localnine"></a>

> **Lemma 5.8** (Collisions are local)**.** Let $`a`$ be a regular map with pattern $`\Phi`$. Let $`i\ne i'`$ be two rows, with sites $`(y,v)`$ and $`(y',v')`$, let $`(\omega,\theta)=\Phi(y,v)`$ and $`(\omega',\theta')=\Phi(y',v')`$, and put $`d=\omega-\omega'`$.
>
> - **(a)** $`a(i)=a(i')`$ if and only if there is an integer $`e\in\{-1,0,1\}`$ such that $`y-y'=d+ek`$ and $`3(\theta-\theta')\equiv 2(e+v-v') \pmod 9`$.
> - **(b)** $`\delta_a(i)=\delta_a(i')`$ if and only if $`y=y'`$, $`\omega=\omega'`$ and $`\theta-v\equiv\theta'-v'\pmod 3`$.
> - **(c)** $`\sigma_a(i)=\sigma_a(i')`$ if and only if there is an integer $`e\in\{-1,0,1\}`$ such that $`y-y'=2d+ek`$ and $`3(\theta-\theta')\equiv e+v-v' \pmod 9`$.

*Proof.* By [(10)](#eq-regnine), the three differences $`a(i)-a(i')`$, $`\delta_a(i)-\delta_a(i')`$ and $`\sigma_a(i)-\sigma_a(i')`$ are respectively equal in $`\mathbb{Z}_n`$ to

```math
\begin{gathered} -2\,(i-i'-d)+(\theta-\theta')\,m,\qquad -3\,(i-i')+2d+(\theta-\theta')\,m, \\ -(i-i'-2d)+(\theta-\theta')\,m, \end{gathered}
```

and $`i-i'=(y-y')+k(v-v')`$. If $`a(i)=a(i')`$, then $`i-i'\equiv d\pmod m`$ because $`m`$ is odd, hence $`y-y'=d+ek`$ for an integer $`e`$, and $`|e|k\le k+1<2k`$ gives $`e\in\{-1,0,1\}`$. Conversely, if $`y-y'=d+ek`$ then $`i-i'-d=k(e+v-v')`$ and $`a(i)-a(i')=k\bigl(-2(e+v-v')+3(\theta-\theta')\bigr)`$, which vanishes in $`\mathbb{Z}_{9k}`$ if and only if the second factor vanishes modulo 9. This proves (a), and (c) is proved in the same way, with $`2d`$ in place of $`d`$; here $`|e|k\le k+3<2k`$ because $`k\ge 5`$. As for (b), since 3 divides $`m`$ and $`n`$, the equality $`\delta_a(i)=\delta_a(i')`$ implies $`2d\equiv 0\pmod 3`$, hence $`d=0`$. Then $`\delta_a(i)-\delta_a(i')=3\bigl(-(i-i')+k(\theta-\theta')\bigr)`$ vanishes in $`\mathbb{Z}_{9k}`$ if and only if $`i-i'\equiv k(\theta-\theta')\pmod{3k}`$, that is, if and only if $`y=y'`$ and $`v-v'\equiv\theta-\theta'\pmod 3`$. ∎

We speak again of $`a`$-, $`\delta`$- and $`\sigma`$-collisions between distinct sites. The first coordinates of two sites in collision now differ, modulo $`k`$, by an integer of absolute value at most 4.

<a id="lem-patternnine"></a>

> **Lemma 5.9.** A regular map $`a`$ with pattern $`\Phi`$ is an admissible sequence if and only if the following six conditions hold.
>
> - **(P1′)** $`\Phi(0,0)=(0,0)`$ and $`\Phi(1,0)=(1,2)`$.
> - **(P2′)** $`\Phi(k-1-y,\,8-v)=(-\omega,\,-1-\theta)`$ for every site $`(y,v)`$, where $`(\omega,\theta)=\Phi(y,v)`$.
> - **(P3′)** No two sites are in $`a`$-collision or in $`\delta`$-collision.
> - **(P4′)** Two sites in $`\sigma`$-collision form one of the pairs $`\{(0,0),(k-2,8)\}`$ and $`\{(1,0),(k-1,8)\}`$.
> - **(P5′)** There are no site $`(y,v)`$, with $`\Phi(y,v)=(\omega,\theta)`$, and no $`e\in\{0,1\}`$ such that $`y=2\omega-1+ek`$ and $`v+e\equiv 3\theta\pmod 9`$.
> - **(P6′)** There is no $`v\le 6`$ such that $`\Phi(0,v)=(0,\,v+2\bmod 3)`$, and no $`v\le 6`$ such that $`\Phi(1,v)=(1,\,v\bmod 3)`$.

*Proof.* The sites of the rows 0, 1, $`n-2`$ and $`n-1`$ are $`(0,0)`$, $`(1,0)`$, $`(k-2,8)`$ and $`(k-1,8)`$, and if $`(y,v)`$ is the site of row $`i`$ then $`(k-1-y,\,8-v)`$ is the site of row $`n-1-i`$.

*Condition (A1).* By [(10)](#eq-regnine), $`a(0)=c_0`$ means $`2\omega(0)+\theta(0)\,m=0`$ in $`\mathbb{Z}_n`$, that is, $`\omega(0)=0`$ and $`\theta(0)=0`$, and $`a(1)=c_1`$ means $`-2+2\omega(1)+\theta(1)\,m=2m`$, that is, $`\omega(1)=1`$ and $`\theta(1)=2`$. This is (P1′). Let $`(\omega,\theta)`$ and $`(\omega',\theta')`$ be the values of the pattern at the sites of the rows $`i`$ and $`n-1-i`$. By [(10)](#eq-regnine),

```math
\begin{aligned} a(n-1-i)-\bigl(n-1-a(i)\bigr)&=2(\omega+\omega')+2c_0+3+(\theta+\theta')\,m \\ &=2(\omega+\omega')+(\theta+\theta'+1)\,m , \end{aligned}
```

which vanishes in $`\mathbb{Z}_n`$ if and only if $`\omega'=-\omega`$ and $`\theta'=-1-\theta`$. This is (P2′).

*Condition (A2).* By Lemma [5.8](#lem-localnine), $`a`$ and $`\delta_a`$ are injective if and only if (P3′) holds.

*Condition (A3).* As in the proof of Lemma [5.4](#lem-pattern), when (A1) holds, (A3) is equivalent to (P4′) together with the absence of a row $`i`$ such that $`\sigma_a(i)=c_0+1`$. By [(10)](#eq-regnine) this equation reads $`-(i-2\omega+1)+\theta m=0`$ in $`\mathbb{Z}_n`$, where $`(\omega,\theta)`$ is the value of the pattern at the site $`(y,v)`$ of $`i`$. It implies $`i\equiv 2\omega-1\pmod m`$, hence $`y=2\omega-1+ek`$ with $`e\in\{0,1\}`$, and then $`i-2\omega+1=k(e+v)`$, so that the equation becomes $`k\bigl(3\theta-(e+v)\bigr)=0`$ in $`\mathbb{Z}_{9k}`$. This is (P5′).

*Condition (A4).* Assume that $`\delta_a`$ is a bijection. By [(10)](#eq-regnine), the equation $`\delta_a(i)=c_1`$ reads $`-3i+2\omega+(\theta-2)\,m=0`$ in $`\mathbb{Z}_n`$. Modulo 3 it gives $`\omega=0`$; it then means $`i\equiv(\theta-2)k\pmod{3k}`$, that is, $`y=0`$ and $`v\equiv\theta-2\pmod 3`$. This row is $`i=vk`$, and $`i\ge 2m+1=6k+1`$ if and only if $`v\ge 7`$. In the same way $`\delta_a(i)=c_0-1`$ reads $`-3i+2\omega+1+\theta m=0`$, which gives $`\omega=1`$, $`y=1`$ and $`v\equiv\theta\pmod 3`$; this row is $`i=1+vk`$, and $`i\ge 6k+2`$ if and only if $`v\ge 7`$. Hence (P6′) is a restatement of (A4). ∎

None of the conditions (P1′)–(P6′) depends on $`k`$, except through the position of the columns $`y=k-1`$, $`k-2`$ and $`k-3`$ and through the term $`ek`$ of Lemma [5.8](#lem-localnine), which relates the first columns to the last ones. In (P5′) the sites concerned lie in the columns $`y=1`$ ($`\omega=1`$, $`e=0`$), $`y=k-1`$ ($`\omega=0`$, $`e=1`$) and $`y=k-3`$ ($`\omega=-1`$, $`e=1`$). No analogue of Lemma [5.5](#lem-third) is needed, and periods can be inserted without any condition of divisibility.

<a id="thm-pumpnine"></a>

> **Theorem 5.10** (Insertion of periods when 3 divides $`m`$)**.** Let $`a_0`$ be a regular admissible sequence of order $`9k_0`$, where $`k_0\ge 7`$ is odd, let $`\Phi_0`$ be its pattern, let $`y^*=(k_0-1)/2`$, and let $`q`$ be a positive even integer. Suppose that there is an integer $`\ell`$ with $`0\le\ell\le y^*`$ such that the interval $`M=[y^*-\ell,\,y^*+\ell]`$ has the following properties:
>
> - **(H1′)** $`\Phi_0(y+q,v)=\Phi_0(y,v)`$ for every $`v`$ whenever $`y`$ and $`y+q`$ belong to $`M`$;
> - **(H2′)** $`2\ell+1\ge q+4`$.
>
> For an integer $`s\ge 0`$ let $`k_s=k_0+sq`$, and define $`\Phi_s`$ on $`\{0,\dots,k_s-1\}\times\{0,\dots,8\}`$ by [(5)](#eq-phis), with $`y`$, $`y^*`$ and $`v`$ in place of $`z`$, $`z^*`$ and $`r`$. Then, for every $`s\ge 0`$, the regular map $`a_s`$ with pattern $`\Phi_s`$ is an admissible sequence of order $`9k_s`$.

*Proof.* The integer $`k_s`$ is odd, and by Lemma [5.9](#lem-patternnine) we have to show that $`\Phi_s`$ satisfies (P1′)–(P6′), knowing that $`\Phi_0`$ does. The identities [(7)](#eq-d1)–[(9)](#eq-d3) of Step 1 of the proof of Theorem [5.6](#thm-pump) hold for the present $`\Phi_s`$, with $`y`$, $`y^*`$, $`v`$ and $`k_s`$ in place of $`z`$, $`z^*`$, $`r`$ and $`m_s`$: their proof only uses (H1) and the fact that $`M`$ contains $`q`$ consecutive integers. Note that $`y^*\ge 3`$ and $`k_0-4\ge y^*`$, because $`k_0\ge 7`$, and that $`2\ell\ge q+3\ge 5`$ by (H2′).

*Intervals of five columns.* Let $`I=[x_0,x_0+4]`$ be an interval contained in $`[0,k_s-1]`$. We claim that there is an integer $`t`$ such that $`[x_0-t,\,x_0-t+4]\subseteq[0,k_0-1]`$ and $`\Phi_s(y,v)=\Phi_0(y-t,v)`$ for all $`y\in I`$ and all $`v`$. If $`x_0+4\le y^*+\ell`$ we take $`t=0`$, by [(8)](#eq-d2). If $`x_0\ge y^*-\ell+sq`$ we take $`t=sq`$, by [(9)](#eq-d3). Otherwise $`x_0\ge y^*+\ell-3\ge y^*-\ell`$ and $`x_0+4\le y^*-\ell+sq+3\le y^*+\ell+sq`$, so that [(7)](#eq-d1) applies to every $`y\in I`$; we take for $`t`$ the multiple of $`q`$ such that $`y^*-\ell\le x_0-t\le y^*-\ell+q-1`$. Then $`x_0-t+4\le y^*-\ell+q+3\le y^*+\ell`$ by (H2′), so the translated interval is contained in $`M`$, where $`\Phi_0(y-t,v)=\Pi(y\bmod q,\,v)`$.

*Conditions (P3′) and (P4′).* Let $`(y,v)\ne(y',v')`$ be two sites in $`a`$-, $`\delta`$- or $`\sigma`$-collision for $`\Phi_s`$. By Lemma [5.8](#lem-localnine), $`y-y'=D+ek_s`$ with $`|D|\le 4`$ and $`e\in\{-1,0,1\}`$. Suppose first that $`e=0`$. Then $`y`$ and $`y'`$ belong to an interval $`I`$ as above, and the sites $`(y-t,v)`$ and $`(y'-t,v')`$ have the same values under $`\Phi_0`$ and the same difference $`D`$ of first coordinates; since the conditions of Lemma [5.8](#lem-localnine) with $`e=0`$ do not involve $`k`$, these two sites are in collision of the same type for $`\Phi_0`$. By (P3′) and (P4′) for $`\Phi_0`$ they form one of the two pairs of (P4′), whose first coordinates differ by $`k_0-2\ge 5`$: a contradiction. Suppose now that $`e\ne 0`$; exchanging the two sites if necessary, $`y-y'=D-k_s`$, so that $`y\le 3`$ and $`y'\ge k_s-4`$. By [(8)](#eq-d2) and [(9)](#eq-d3), $`\Phi_s(y,v)=\Phi_0(y,v)`$ and $`\Phi_s(y',v')=\Phi_0(y'-sq,v')`$, and the sites $`(y,v)`$ and $`(y'-sq,v')`$ satisfy $`y-(y'-sq)=D-k_0`$: by Lemma [5.8](#lem-localnine) with $`e=-1`$ they are in collision of the same type for $`\Phi_0`$. By (P3′) and (P4′) for $`\Phi_0`$, this is a $`\sigma`$-collision and $`\{(y,v),(y'-sq,v')\}`$ is $`\{(0,0),(k_0-2,8)\}`$ or $`\{(1,0),(k_0-1,8)\}`$. Hence there is no $`a`$- or $`\delta`$-collision for $`\Phi_s`$, and $`\{(y,v),(y',v')\}`$ is $`\{(0,0),(k_s-2,8)\}`$ or $`\{(1,0),(k_s-1,8)\}`$.

*Conditions (P1′), (P5′) and (P6′).* They only involve the columns 0 and 1, on which $`\Phi_s=\Phi_0`$ by [(8)](#eq-d2), and the columns $`k_s-1`$ and $`k_s-3`$, on which $`\Phi_s(y,v)=\Phi_0(y-sq,v)`$ by [(9)](#eq-d3); these are the columns $`k_0-1`$ and $`k_0-3`$ of $`\Phi_0`$. As the forbidden values do not depend on $`k`$, these three conditions hold for $`\Phi_s`$ because they hold for $`\Phi_0`$.

*Condition (P2′).* Let $`\iota'`$ denote the involution $`(\omega,\theta)\mapsto(-\omega,\,-1-\theta)`$, let $`(y,v)`$ be a site and let $`y'=k_s-1-y`$. Note that $`k_s-1-y^*=y^*+sq`$. If $`y\le y^*`$, then $`y'\ge y^*+sq`$ and $`\Phi_s(y',8-v)=\Phi_0(k_0-1-y,\,8-v)=\iota'(\Phi_0(y,v))=\iota'(\Phi_s(y,v))`$ by (P2′) for $`\Phi_0`$; the case $`y\ge y^*+sq`$ is symmetric. If $`y^*<y<y^*+sq`$, then $`y'`$ satisfies the same inequalities. Choose $`y_1\in M`$ with $`y_1\equiv y\pmod q`$; then $`k_0-1-y_1\in M`$, because $`M`$ is symmetric about $`y^*`$, and $`k_0-1-y_1\equiv y'\pmod q`$. By [(7)](#eq-d1) and (P2′) for $`\Phi_0`$, $`\Phi_s(y',8-v)=\Phi_0(k_0-1-y_1,\,8-v)=\iota'(\Phi_0(y_1,v))=\iota'(\Phi_s(y,v))`$. ∎

**Base sequences.** Regular admissible sequences of order $`9k`$ whose pattern satisfies (H1′) were found with the same solver. With the period $`q=4`$, two of them suffice, one for each residue of $`k`$ modulo 4; each was obtained in less than a second. They are listed in the second part of [Appendix D](appendix-d-base-sequences.md#app-bases), and their parameters are as follows.

| $`k_0`$ | $`9k_0`$ | $`y^*`$ | $`\ell`$ | $`M`$ | $`2\ell+1`$ | $`q+4`$ | values of $`k`$ obtained |
|--:|--:|--:|--:|:-:|--:|--:|:--|
| 11 | 99 | 5 | 4 | $`[1,9]`$ | 9 | 8 | $`k\equiv 3 \pmod{4}`$ |
| 13 | 117 | 6 | 4 | $`[2,10]`$ | 9 | 8 | $`k\equiv 1 \pmod{4}`$ |

<a id="prop-ninebases"></a>

> **Proposition 5.11** (computer verification)**.** Each of the two sequences of the second part of [Appendix D](appendix-d-base-sequences.md#app-bases) is an admissible sequence, is regular, and satisfies the hypotheses (H1′) and (H2′) of Theorem [5.10](#thm-pumpnine) with $`q=4`$ and with the value of $`\ell`$ given above.

<a id="sec-bases"></a>

## 5.4. Proof of Theorem [1.3](01-introduction.md#thm-infinite) and
Corollary [1.4](01-introduction.md#cor-odd)

*Proof of Theorem [1.3](01-introduction.md#thm-infinite).* By Proposition [4.1](04-admissible-sequences.md#prop-small) there is no admissible sequence of order 9 or 15. Let $`m\ge 7`$ be odd. Suppose first that $`m`$ is coprime to 3. If $`m\le43`$, an admissible sequence of order $`3m`$ is given in [Appendix A](appendix-a-sequences-of-small-order.md#app-odd). Otherwise $`m\ge47`$. Let $`m_0`$ be the integer of Table [2](#tab-bases) such that $`m_0\equiv m\pmod{18}`$; since $`m_0-18<47\le m`$ we have $`m_0\le m`$, and Proposition [5.7](#prop-bases) and Theorem [5.6](#thm-pump), applied with $`q=18`$ and $`s=(m-m_0)/18`$, give an admissible sequence of order $`3m`$. Suppose now that $`m=3k`$, where $`k\ge 3`$ is odd. If $`k\le 9`$, an admissible sequence of order $`9k\in\{27,45,63,81\}`$ is given in [Appendix A](appendix-a-sequences-of-small-order.md#app-odd). Otherwise let $`k_0=11`$ if $`k\equiv 3\pmod 4`$ and $`k_0=13`$ if $`k\equiv 1\pmod 4`$; then $`k_0\le k`$, and Proposition [5.11](#prop-ninebases) and Theorem [5.10](#thm-pumpnine), applied with $`q=4`$ and $`s=(k-k_0)/4`$, give an admissible sequence of order $`9k`$. ∎

*Proof of Corollary [1.4](01-introduction.md#cor-odd).* Let $`n\ge 5`$ be odd, $`n\ne 9`$. If $`n`$ is coprime to 6, the cyclic square $`(i,j)\mapsto j-2i`$ is an $`n`$-colouring. The order $`n=15`$ belongs to the list [(1)](01-introduction.md#eq-known). In all other cases $`n=3m`$ with $`m\ge 7`$ odd, Theorem [1.3](01-introduction.md#thm-infinite) provides an admissible sequence of order $`n`$, and Theorem [3.3](03-odd-multiples-of-3.md#thm-construction) applies. ∎

Theorem [1.3](01-introduction.md#thm-infinite) depends on the computer only through Propositions [5.7](#prop-bases) and [5.11](#prop-ninebases) and through the admissibility of the sequences of [Appendix A](appendix-a-sequences-of-small-order.md#app-odd), all of which are checked by a short program. As a safeguard against an error in the proofs of Theorems [5.6](#thm-pump) and [5.10](#thm-pumpnine), we also constructed the sequence given by these theorems for each of the 981 odd integers $`m\le2001`$ to which they apply, and checked conditions (A1)–(A4) directly; for the 181 of them with $`m\le401`$, that is, for orders up to 1203, and for the orders $`3^7=2187`$ and $`3^8=6561`$, the square $`L^{\!*}`$ of Theorem [3.3](03-odd-multiples-of-3.md#thm-construction) was moreover expanded and verified cell by cell.

<a id="sec-remarks5"></a>

## 5.5. Remarks

**Periods.** In the proof of Theorem [5.6](#thm-pump), the hypothesis that $`q`$ is a multiple of 9 is used for (P6) only, through Lemma [5.5](#lem-third). A pattern of period 6 can also be used, provided that three periods are inserted at a time, and then $`2\ell+1\ge 18`$ suffices in (H2). Base sequences with such a pattern exist for $`m\equiv 1\pmod 6`$, for instance for $`m\in\{55,61,67,73\}`$, but we found none for $`m\equiv 5\pmod 6`$: for $`m\in\{53,59,65\}`$ the solver shows that no regular admissible sequence has a pattern of period 6 on the interval $`[z^*-9,\,z^*+9]`$. When 3 divides $`m`$, it shows in the same way that the period $`q=2`$ is impossible for $`k\in\{15,21,31,41,51\}`$, whatever the interval $`M`$ allowed by (H2′), and that for $`k=9`$ no regular admissible sequence has a pattern of period 4 on $`[0,8]`$.

**Regular sequences of small order.** When $`m`$ is coprime to 3, regular admissible sequences can be enumerated by backtracking, the sites being processed in the order of the coordinate $`z`$, in which the constraints are local. Table [3](#tab-regular) gives their numbers for $`m\le 35`$. The unique admissible sequence of order 21 is not regular, and only two of the $`1\,504`$ admissible sequences of order 33 are: regular sequences form a very thin subfamily. Nevertheless the solver finds a regular admissible sequence of order $`3m`$ for every odd $`m`$ with $`9\le m\le 63`$ other than $`m=13`$, so that, by Theorems [5.6](#thm-pump) and [5.10](#thm-pumpnine), regular admissible sequences of order $`3m`$ exist for every odd $`m\ge 9`$ except $`m=13`$. None of the sequences of [Appendix A](appendix-a-sequences-of-small-order.md#app-odd), which were found by the searches of Section [4](04-admissible-sequences.md#sec-search), is regular.

<a id="tab-regular"></a>

**Table 3.** Number of regular admissible sequences of order $`3m`$, for $`m`$ coprime to 6 (exhaustive enumeration).

| $`m`$ | 7 | 11 | 13 | 17 | 19 | 23 | 25 | 29 | 31 | 35 |
|:--|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|
| number of sequences | 0 | 2 | 0 | 3 | 1 | 4 | 22 | 25 | 66 | 152 |
