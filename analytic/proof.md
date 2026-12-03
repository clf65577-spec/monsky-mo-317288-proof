---
title: "A ternary block induction for Monsky’s minimum degrees"
subtitle: "Mathematical manuscript for independent review"
date: "2 December 2026"
geometry: "margin=25mm"
fontsize: 11pt
colorlinks: true
linkcolor: teal
---

This manuscript gives a proposed proof of the three degree recursions in [Paul Monsky’s MathOverflow question 317288](https://mathoverflow.net/questions/317288). The simultaneous induction is mathematical and needs no computational bounds. Parts of it have been checked in Lean. The full proof has not been checked in Lean or reviewed by an independent mathematician. This document was prepared with AI assistance.

## Statement and outline

Work over $\mathbb F_3$. Write $\mathcal B:\mathbb F_3[z]\to\mathbb F_3[x]$ for the linear operator with columns
$$
 B_0=0,\quad B_1=1,\quad B_2=x,\qquad B_{j+3}=xB_{j+1}-x^3 B_j.
$$
Induction gives $\deg B_j< j$, where $\deg0=-\infty$. Write $b(j)$ for the smallest output degree among inputs of degree exactly $j$. This minimum is attained, since the set of inputs is finite and nonempty.

**Proposed theorem.** With $M(n)=b(3n)$, for every $n\ge0$,
$$
 M(9n)=9M(n)-1,\quad M(9n+1)=9M(n)+5,\quad M(9n+3)=9M(n)+8.
$$
All three affine operations fix $-\infty$. In the original problem $A(tf(t^3))=t\mathcal B(f)(t^3)$ by the three initial columns and the recurrence. The degree relation is $d_{\min}(9n+1)=3M(n)+1$, with the same convention at $-\infty$.

The main idea is to use the kernel of an initial square of the matrix at size $p=3^a$. Its cokernel can be tested by reversing the same kernel. Enlarging the square to size $3p$ gives two successive obstructions to cancellation. The first is a symmetric pairing $Q$ on the kernel. The second, $\beta$, acts on the radical of $Q$. The rank of each relevant part, the degrees of the kernel basis, and the signs of the pivots are proved together. This avoids assuming that a predicted kernel vector already exists.

## Three blocks

At scale $p=3^a$, use $V_p=\mathbb F_3[x]_{<p}$ in increasing monomial order, identifying the input variable $z$ with $x$ when needed. Use the nondegenerate symmetric pairing $(f,g)=[x^{p-1}]fg$ and write a star for its adjoint. At scale $3p$ the block indices 0, 1, 2 are reversed in this pairing. Use $B$ for $\mathcal B$ restricted to $V_p$, and $E=B^*$. Let $U,D$ be the lowest and middle output blocks of $\mathcal B(z^p f)$, and $W=U^*$. Primes denote scale $3p$.

$$
 B'=\begin{pmatrix}B&U&0\\0&D&B+W\\0&0&E\end{pmatrix},\qquad
 D'=\begin{pmatrix}-B&E-U&D\\0&-D&B-W\\0&0&-E\end{pmatrix},
$$
$$
 U'=\begin{pmatrix}0&0&0\\U&0&0\\D&B+W&U\end{pmatrix},\qquad D^*=D.
$$

Here is a simultaneous proof. Put $t=x^p$ and write $S_j f=\mathcal B(z^{jp}f)$ for $f\in V_p$. Frobenius applied to the column recurrence gives $S_{j+3}=t S_{j+1}-t^3 S_j$. Indeed the forward shift commutes with multiplication by $x$ and their defining operator relation on the column sequence can be raised to the $p$th power. Maintain
$$
 S_0=B,\quad S_1=U+tD,\quad S_2=t(B+W)+t^2E.
$$
This holds at $p=1$ where $B=D=0,U=1$. The first three columns of blocks give $B'$. The next three give $U',D'$ as above, and $D'^*=D'$ by reversing block indices and taking adjoints. For clarity, the final three are
$$
\begin{aligned}
 S_6&=t^3(B+W)+t^4(E+U)+t^5D+t^6B,\\
 S_7&=t^3 U+t^4D+t^5 W+t^6(E+U)+t^7D,\\
 S_8&=t^4(B+W)+t^5E+t^7W+t^8E.
\end{aligned}
$$
Read them as three input blocks. Output blocks 0–2 vanish, blocks 3–5 give $B'+U'^*$ and 6–8 give $B'^*$. This proves the induction. The following differences are useful.
$$
 L=D-B-E,\qquad \Delta=W-U,\qquad
 L'=\begin{pmatrix}0&0&D\\0&0&0\\0&0&0\end{pmatrix},\quad
 \Delta'=\begin{pmatrix}W&0&0\\E&0&0\\0&-B&-U\end{pmatrix}.
$$

## Inductive notation

We will have $K=\ker B=\ker E=\ker D$ and the symmetric form $Q(k,l)=(Uk,l)$ on $K$, with radical $A$. The three operators have image $K^\perp$. Inverses of these three operators on that common image mean any preimage, unique modulo $K$, with linear choices. For $k\in A$ put
$$
 V_k=Uk,\ W_k=Wk,\ X_k=B^{-1}V_k,\ Z_k=B^{-1}W_k,\ T_k=D^{-1}V_k,\ Y_k=D^{-1}W_k.
$$
Here and below a vector family is a map from its indexed parameter space. Write $[S,T]$ for the Gram matrix with row-family $S$ and column-family $T$, so $[S,T]=[T,S]^t$. Write
$$
 \beta=[Y,W],\quad \alpha=[T,W],\quad \delta=[T,V],\quad
 \Omega=[D^{-1}\Delta K,\Delta K],\quad \Gamma=[D^{-1}\Delta K,W_A].
$$
Subscripts are omitted for families indexed by $A$. When standing for a family inside a Gram matrix, $K$ denotes its ordered basis and $W$ without an explicit argument denotes the columns $W_k$ for $k$ in the ordered basis of $A$. $\Delta K\subset K^\perp$ by symmetry of $Q$. Inverse Grams with $D$ are well defined since all tested images are orthogonal to $K$. Also $L=L^*$ and $LK=0$, so preimages of $LX$ exist. If $\beta$ is nonsingular then
$$
 K'=K\oplus\{\widehat k=(-X_k,k,0):k\in A\}.
$$
In fact in the kernel of $B'$ the last block $c\in K$, and the middle equation forces $c\in A$ and $b=-Y_c\bmod K$. The first equation tested on $A$ forces $\beta(c,A)=0$. Hence $c=0$, giving the formula. For $D'$ the last and middle equations give exactly the same restrictions, and testing the first against $K$ again gives $(Ub,K)=0$. With $c=0$ one gets the identical kernel. The formula for $E'$ also kills this kernel, hence has the same kernel by equality of ranks. We thus never assume a degree bound on unknown pivots to continue the induction.

The embedded $K$ is in the radical of $Q'$, and by the block formulas
$$
 Q'(\widehat k,\widehat l)=\gamma(k,l),\qquad
 \gamma=[X,DX]-[X,W]-[W,X].
$$
In particular symmetry propagates. Degree order always puts the old basis first, then the lifts in the order of their parameters. Working in these monic bases is sufficient since a monic change of basis preserving degrees adds only earlier vectors.

For equally sized ordered spaces, write $H\sim c$ if the entries with $i+j<n-1$ vanish and those with $i+j=n-1$ are $c$ (indices begin at zero). Equivalently row reversal gives upper triangular with constant diagonal $c$. This convention is preserved by transposition. Products $H_1H_2^{-1}H_3\sim c_1c_3/c_2$ when $c_2\ne0$. In particular the coefficient map $H_2^{-1}H_3$ is upper triangular with diagonal $c_3/c_2$. For example, if $J$ reverses coordinates, $JH_1H_2^{-1}H_3=(JH_1)(JH_2)^{-1}(JH_3)$. Moreover any upper triangular substitution in either index preserves the zero triangle and multiplies the boundary entries by the corresponding diagonal. In what follows, “weak diagonal $c$” means the entire assertion $H\sim c$, including the zeros. A strictly upper triangular substitution makes the boundary zero as well. These rules apply to nonsymmetric forms.

At odd exponent $a$ the claims are
$$ Q=0,\qquad \beta\sim1,\quad \alpha\sim-1,\quad\delta\sim0. $$
At even exponent $a\ge2$ the kernel is two copies of the previous kernel. Its first copy is $A$, and on the second $Q\sim1$. On $A$,
$$\beta=\alpha=\delta,\qquad\beta\sim1.$$
The supplementary claim on both parities is that for any two families $S_1,S_2$ selected from $X,Z,Y,T$, each of $[S_1,(B+D)S_2]$, $[S_1,(E+D)S_2]$ vanishes in the triangle $i+j\le n-1$ of $A$. On even levels these vanish everywhere. Consequently for pairings with $V,W$ a preimage via $B$ can be replaced by minus the corresponding preimage via $D$ in this triangle, since $D^*=D$. For instance, $[X,W]=[X,DY]=[DX,Y]$ agrees with $-[V,Y]$ throughout the triangle. In particular $[X,V]\sim-\delta_{\rm diag}, [X,W]\sim-\alpha_{\rm diag}$, and $\gamma\sim1$ at odd levels. At even levels $\gamma=0$ identically.

**Initial case.** At $p=3$, in the monomial basis $e_0,e_1,e_2$, $B=E$ is the left shift, $D=-B$, $K=\langle e_0\rangle$, $V=e_1$ and $W_{e_0}=e_0+e_1$. Choose $X=e_2$, $Z=e_1+e_2$, $T=-X$, $Y=-Z$. This gives $Q=0$, $\beta=1$, $\alpha=-1$, $\delta=0$, $L=B+D=E+D=0$.

**Order of proof.** At each step the old $\beta$ first gives the entire new common kernel. Old $\gamma$ gives the new $Q$ and hence its radical. Only then do we take the new preimages. They exist for every new radical source by the image formula, and for the difference of sources on the entire new kernel by symmetry. The previous dimensions double at odd-to-even steps and grow by a factor of $3/2$ at even-to-odd steps. The extra estimates below on $\Omega,\Gamma$ are part of the even assertion for use in the next odd step.

## General formulas on the old kernel

All old $k$ belong to $A'$. Write $T'_k=(t,b,c)$. Then
$$
 c=-k+r,\ r\in A,\quad Db=\Delta k-Wr,\quad Bt=(E-U)b,\quad (b,WK)=0.
$$
Indeed $Dc=Bc=0$ and the last orthogonality follows by testing the bottom equation. Testing $b$ against $W_A$ gives the coefficient map $r=\beta^{-1}\Gamma^t k$ (in coordinates). The $V'$ source of an old $l$ is $(0,Ul,0)$, while its $W'$ source differs by $(Wl,0,0)$. A $D'$-preimage of their difference is $(s,-l,0)$ with $Bs=-\Delta l$. Hence on old-by-old pairs
$$
 \delta'=-\Omega+\Gamma\beta^{-1}\Gamma^t,\qquad
 \alpha'=\delta'-Q,\qquad \beta'=\delta'+Q.
$$
In fact $(b,Ul)=-(b,\Delta l)$ and the extra pairing with $Wl$ in the low block is $(c,Wl)=-Q(k,l)$. The difference-difference Gram is zero.

For any preimage by $B'$ or $D'$ of either source of an old vector, the last component lies in $K$. Thus the supplementary vanishings hold identically between old vectors: $(B'+D')$ has blocks $(0,1)=E,(0,2)=D,(1,2)=-B$, and its adjoint is $E'+D'$. Testing between two such preimages gives zero.

## From odd to even exponents

At the old odd scale $A=K$, so $\Omega=\beta-\alpha-\alpha^t+\delta\sim0$, $\Gamma=\beta-\alpha\sim-1$. It follows that the three new forms coincide and are $\sim1$ on old $K$. Since $\gamma\sim1$, the radical of $Q'$ is precisely this old $K$. This proves the even-scale claims.

We need two additional estimates at this even scale. With old $K$ first and lifts second,
$$
 \Omega'=\begin{pmatrix}0&0\\0&H\end{pmatrix},\qquad
 \Gamma'=\binom{0}{G},\qquad H\sim1,\quad G\sim-1 .
$$
Old-by-lift vanishing for $\Omega'$ follows by pairing $(s,-k,0)$ with $\Delta'\widehat l=(-WX_l,-EX_l,0)$. The other old vanishings follow from the old-by-old formulas.

Here is a useful extra vanishing at odd scales. In the lower triangle including the anti-diagonal, $[LX,D^{-1}LX]=0$. At scale 3 it is trivial since $L=0$. Otherwise, for all indices from the previous even-scale kernel (the first two thirds) $LX=0$, because $L$ has only its top-to-bottom block and the top component of $X$ is in the preceding kernel. Every pair in the triangle includes at least one such index. The inverse pairing is symmetric, since $D^*=D$. Also $[LX,S]$ vanishes there for all four preimage families by the supplementary claim, since $L=-(B+D)-(E+D)$.

To compute $G$, pair $\Delta'\widehat k$ with $Y'_l=(t,b,c)$. Here
$$
 Db=-V_l-W_c,\quad (b,WK)=0,\quad c=-\beta^{-1}\alpha^t l,
$$
so $c$ respects the order with diagonal 1. The value is
$$
 -(X_k,V_c)-(EX_k,b)
 =-(X_k,V_c)+(X_k,V_l+W_c)+(V_k,b)+(LX_k,b).
$$
The last term vanishes in the triangle using $b=-T_l-Y_c\bmod K$. The first term and the $V_l$ part have zero weak diagonal. The $W_c$ part has weak diagonal 1, and $(V_k,b)$ has weak diagonal 1. This gives $G\sim-1$.

For $H$ instead take $(t,b,c)=D'^{-1}\Delta'\widehat l$. Then
$$Db=EX_l-W_c,\qquad (b,W_k)=(X_l,V_k).$$
Thus $b=X_l-T_l-D^{-1}LX_l-Y_c\bmod K$. Testing with $W_k$ shows that $c$ respects the order with diagonal $-1$ (the right side for $\beta(k,c)$ has weak diagonal $1-(-1)-0-0=-1$). Compute
$$
 H(k,l)=-(X_k,V_c)-(X_k,EX_l-W_c)+(V_k,b)+(LX_k,b).
$$
The last term vanishes by the two supplementary vanishings just proved. $(X_k,EX_l)=(V_k,X_l)$ has zero weak diagonal. The $W_c$ term gives $-1$ and $(V_k,b)$ gives $-1$ from the $-Y_c$ term. Thus $H\sim1$.

## From even to odd exponents

Use the order old radical, old active, new lift. Each part has the size of the kernel two scales back. We already know $Q'=0$ since $\gamma=0$. For old-by-old entries the formula for $\delta'$ and the just-proved extra estimates at the even scale give zero if either index is in the old radical, and $\sim0$ in the central square (weak diagonal $-1+(-1)^2/1$). Thus $\beta'$ and $\alpha'$ have respectively weak diagonals $1,-1$ in that square and vanish in the other old-by-old blocks. It remains to check old radical against new lift, and its transpose. No pairing of two new lifts is required.

Hereafter $k,l\in A$. At this even scale, $A$ consists of old vectors from the preceding odd scale, so $LX_l=0$ and
$$
 C_l=-DX_l+W_l=-EX_l+\Delta l.
$$
This $C_l$ is the top component of both sources of $\widehat l$ at the new scale. For $T'_k=(t,b,c)$, the old-by-old formulas and $\Gamma|_A=0$ give
$$
 c=-k,\quad Db=\Delta k,\quad (b,WK)=0,\quad Bt=(E-U)b.
$$
We may choose $b$ such that $Bb=Eb=-\Delta k$. Indeed, in blocks at the preceding odd scale (denote by subscript 0), $k=(k_0,0,0)$ and $\Delta k=(W_0 k_0,0,0)$ so $(-Z_{0,k_0},0,0)$ solves the $D$ equation, and corrections by $K$ do not change the asserted identities. Also $(b,UK)=0$ by the old-radical rows of $\Omega$. Put $b=b_k$.

For any preimage at the new scale of an old-radical source, the middle component $n$ satisfies $Bn=En=\pm\Delta k$. For $D'$ this follows as above, adding the preimage $(s,-k,0)$ of the difference. For $B'$ one may take $c=k$, $n=-b_k$, since $(Ub_k,K)=0$ permits solving the bottom equation for either source. All choices differ by the common kernel. For a preimage of a new-lift source the top component $m$ satisfies $Em=\pm C_l$. In the previous odd-scale blocks $C_l$ has zero top component because $X_l$ there has top component in $K_0$. Thus $m$ also has top component in $K_0$. Consequently $(\Delta k,m)=0$ since $W_0 k_0\perp K_0$. This proves the supplementary vanishings on the full cross rectangle, using the three blocks of $B'+D'$ and their adjoints. Together with old-by-old vanishings this suffices.

The two source differences have zero inverse Gram in this rectangle as above. Moreover
$$
 \Gamma'(k,\widehat l)=(s,C_l)+(k,(E+U)X_l)=(W_k,X_l),\qquad
 \Gamma'(\widehat l,k)=(W X_l,k)-(EX_l,b_k-k)=(X_l,W_k).
$$
For the first equality choose $s$ in the bottom third as $(-Z_{0,k_0},0,0)$, so $(s,C_l)=0$. For the second use $Y'_k=T'_k+(s,-k,0)$ and $Bb_k=-\Delta k$. Both cross rectangles of $\Gamma'$ thus have weak diagonal $-1$ by the even-scale claims. Once $\delta'(k,\widehat l)\sim0$ is shown, bilinearity using $W'=U'+\Delta'$ gives $\alpha'\sim-1$ in both cross rectangles and $\beta'\sim1$ there.

### The outer rectangle cancellation

The new inverse Gram for the two $V'$ sources equals
$$
 \delta'(k,\widehat l)=(t,C_l)-(b_k,U X_l)
 =-(\Delta b_k,X_l)+(U b_k,b_l).
$$
Indeed insert $C_l=-E X_l+\Delta l$, $Bt=(E-U)b_k$, and $\Delta l=-E b_l$. The terms $(b_k,V_l)$ and $(E b_k,b_l)$ vanish by the above orthogonality and previous-scale block supports.

Expand these two terms one scale further. For the rest of this subsection, drop the subscripts 0 on the operators and families of the **preceding odd scale**, use $k,l,g$ for its kernel indices and use $\mathrm{ev}$ to mark even-scale objects. We may take
$$
 b_k=(a_k,d_k,0),\qquad a_k=-Z_k-X_{d_k},\qquad d_k\in K.
$$
This follows from the previous choice of a bottom-third solution plus an arbitrary kernel correction (an embedded kernel summand is unnecessary since it does not affect orthogonality). The constraint $(U_{\rm ev} b_k,\widehat g)=0$ gives
$$
 \gamma(d_k,g)=(Z_k,W_g-D X_g).
$$
Indeed the left-side pairing before imposing zero is $(a_k,W_g-D X_g)-(W_{d_k},X_g)$. Since $[Z,W]\sim-1$, $[Z,V]\sim1$ and $[Z,DX]\sim-[Z,V]\sim-1$, the right side has weak diagonal zero. Thus $k\mapsto d_k$ is strictly upper triangular in coordinates, so $a$ can be replaced by $-Z$ in all weak Gram calculations involving the named families.

Write $X_{{\rm ev},l}=(s_l,n_l,c_l)$. From $B_{\rm ev}X_{{\rm ev},l}=U_{\rm ev}(l,0,0)$,
$$
 c_l\in K,\quad n_l=T_l-Y_{c_l}\bmod K,\quad (n_l,WK)=0,\quad c_l=\beta^{-1}\alpha^t l.
$$
Hence $l\mapsto c_l$ is upper triangular with diagonal $-1$. Now
$$
 (\Delta_{\rm ev} b_k,X_{{\rm ev},l})=(a_k,V_{c_l}+B n_l),\qquad
 (U_{\rm ev} b_k,b_l)=(Da_k+W_{d_k},a_l)+(a_k,W_{d_l}).
$$
By the supplementary vanishing, $B n_l$ can be replaced in these pairings by $-D n_l=-V_l+W_{c_l}$. Thus the first expression has weak diagonal that of $[-Z,V-W]$, namely $1$. The second has that of $[DZ,Z]$, also $1$ since $[BZ,Z]=[W,Z]\sim-1$. They cancel. This proves $\delta'\sim0$ on the outer rectangle and completes the simultaneous induction.

## From the pairings to the four families of pivots

Here we give both inequalities for the minimum directly. In particular, nondegeneracy without the degree ordering would not suffice. At each scale the previous induction gives a monic degree-ordered basis of $K$. Any degree cutoff retains precisely the preceding basis vectors up to that cutoff, because their leading monomials are distinct.

**Reversal lemma.** For a subspace $S\subset V_p$ and $0\le e<p$, a linear functional on $S$ can be written as $(H,-)|_S$ with $\deg H\le p-1-e$ if and only if it vanishes on $S\cap V_e$. For sufficiency extend it to $S+V_e$ by zero on $V_e$, then to $V_p$ by linear extension. Nondegeneracy and the pairing with monomials of degree $<e$ give the required representative. Necessity follows by degree. If the functional is nonzero on a vector of degree $e$, the bound is sharp.

**Pivots from $\beta$.** Label the radical basis $F_i$ with degrees $d_i$ in increasing order and write $\bar i$ for its reversed index. The input degree $2p+d_i$ has minimum $p-1-d_{\bar i}$. Indeed, if the output is supported in the lowest block, the top input $c$ is in $K$ and the middle equation forces $c\in A$. The middle input must be $-Y_c+k$, $k\in K$. On any $g\in A$ the lowest output pairs to $-\beta(c,g)$. Testing $F_{\bar i}$ gives a nonzero value because the leading coordinate of $c$ at $i$ is nonzero and all earlier contributions vanish. This proves the lower bound. If the output extends above the lowest block the bound holds immediately.

For attainment put $c=F_i$. Apply the reversal lemma to $-\beta(c,-)$ on $A$ to choose an output $H$ of the asserted degree. With initial middle input $-Y_c$, the discrepancy $(H+UY_c,-)|_K$ annihilates $A$. It equals $Q(k,-)$ for some $k\in K$, by symmetry and rank-nullity for $Q$. Set the middle input to $-Y_c+k$. The remaining discrepancy belongs to $K^\perp=\operatorname{im} B$, so choose the lowest input accordingly.

**Pivots from $Q$.** At even scales let $F_i$ now denote the ordered active basis and $e_i$ its degrees. The two pairs of input and minimum output degrees are
$$
 (p+e_i,\ p-1-e_{\bar i}),\qquad
 (2p+e_i,\ 2p-1-e_{\bar i}).
$$
In the first case, to have output below $p$ the middle input must be in $K$. Pair the lowest output with $F_{\bar i}$. The pairing is $Q$ applied to the middle input and $F_{\bar i}$, hence nonzero. Conversely take middle input $F_i$ and represent $Q(F_i,-)$ on $K$ by a lowest output of degree $p-1-e_{\bar i}$. This is possible by the radical and triangle properties. The discrepancy from $UF_i$ lies in $\operatorname{im}B$.

In the second case, to have output below $2p$ the top input must be in $K$. Pair the middle output with $F_{\bar i}$ to obtain $Q$ with arguments exchanged. For attainment take top input $F_i$ and represent $Q(-,F_i)$ on $K$ in the middle block, again using the reversal lemma. The discrepancy from $WF_i$ lies in $\operatorname{im}D$. Lower output coefficients are immaterial. Thus the two terminals use exactly the same symmetric form.

## Base-nine digits and arbitrary higher digits

Let $R=9^\ell$ and $w=(s_0,\ldots,s_{\ell-1})$ with $s_i\in\{0,1,3\}$. Digit zero in the indexing is the least significant position. Put $v(w)=\sum_i s_i9^i$. Form $\bar w$ by swapping 0 and 3 and keeping 1. This reverses the numerical order on words of a fixed length by the highest differing digit. Write
$$
 S_\ell=\{3v(w)\},\qquad \psi(w)=R-1-3v(\bar w).
$$
The sums in $\psi$ use the positional contributions $-1,5,8$ for $0,1,3$ respectively.

At $p=3R$ the kernel degrees are $S_\ell$. At $p=9R$ the radical degrees are $S_\ell$ and active degrees are $3R+S_\ell$. This follows inductively starting from $S_0=\{0\}$. The first multiplication by 3 adds all middle lifts, the second only lifts of the old radical. The resulting degrees are exactly
$$ S_{\ell+1}=S_\ell\ \sqcup\ (3R+S_\ell)\ \sqcup\ (9R+S_\ell). $$
Consequently $M(n)=-\infty$ whenever the base-nine digits of $n$ are all in $\{0,1,3\}$, including $n=0$. At $p=9R$ the whole kernel has degree at most $(p-1)/2$. The pairing $Q$ on this kernel is precisely the kernel pairing used in the smaller window of the previous computations. Indeed, $\mathcal B(z^p f)=x^{(p-1)/2}P(f)$ on the kernel, with $P$ defined below. Thus $Q(f,g)=[x^{(p-1)/2}]P(f)g$.

For $n=rR+v(w)$ the preceding pivots give $J=3n$ and $I=M(n)$ as follows.
$$
\begin{array}{c|c|c|c}
r & \text{form and scale}&J&I\\\hline
2&\beta,\ 3R&6R+3v(w)&2R+\psi(w)\\
4&Q,\ 9R&12R+3v(w)&5R+\psi(w)\\
6&\beta,\ 9R&18R+3v(w)&8R+\psi(w)\\
7&Q,\ 9R&21R+3v(w)&14R+\psi(w)
\end{array}
$$
This proves both seed conditions of the reduction. For completeness we finish the passage to arbitrary inputs without relying on that reduction.

**Translation lemma.** For $q=3^a$, a finite pivot $b(J)=I$ with $J-I<(3q+1)/2$ gives $b(J+3q)=I+3q$. To see this, work in
$$ \mathbb F_3[x,u]/(u^3-xu+x^2),\qquad z=u-x. $$
The $u$ coordinate of $f(z)$ is $\mathcal B(f)$ by the initial values and $z^3=xz-x^3$. Denote the $u$ coordinate of $u f(z)$ by $P(f)$. With both variables of weight one the reduction never increases weight, so $\deg P(f)\le\deg f$. By repeated cubing $z^q=x^h(u-c)$, $h=(q-1)/2$, where $c=\sum_{i=0}^a x^{(3^i+1)/2}$. Thus
$$
 \mathcal B(z^{3q} f)=(-x^{3q}-x^{q+h}c)\mathcal B(f)+x^{q+h}P(f).
$$
The multiplier of $\mathcal B(f)$ has degree $3q$. For $\deg f=J$ the last term has degree $\le q+h+J<3q+I$. A general input of degree $3q+J$ is $z^{3q} f+g$ with $\deg g<3q$, and $\mathcal B(g)$ has degree less than $3q$. Thus all such inputs have output degree $3q+\deg\mathcal B(f)$, proving the lemma.

For the four seeds $J-I\le g_rR+(R-1)/8$ with $g_r=4,7,10,7$ respectively. Translation with $q=9R$ adds arbitrary multiples of $9R$ to $n$ without changing the gap. For terminal 2 use also $q=3R$, giving terminals 5 and 8. Now take the first digit outside $\{0,1,3\}$ starting at the least significant position. The preceding formulas cover this digit and allow arbitrary higher digits. Prepending a low digit $s$ multiplies the high part and the scale by 9, and transforms $\psi$ to $9\psi+c_s$ with $c_s=-1,5,8$ respectively. Therefore $M(9n+s)=9M(n)+c_s$. For an all-exceptional input the same holds with both sides $-\infty$. Returning to the original degrees gives
$$
\begin{aligned}
 d_{\min}(81n+1)&=9d_{\min}(9n+1)-11,\\
 d_{\min}(81n+10)&=9d_{\min}(9n+1)+7,\\
 d_{\min}(81n+28)&=9d_{\min}(9n+1)+16 .
\end{aligned}
$$

## Consequences for the original kernel tables

For the terminals 4 and 7, put $n=3^\ell$ here for the size of the active block. The table for a fixed length is shared by all words of that length. A word selects one row, not a different full table. Index the words in increasing numerical order and use the ordered active basis $F_i$. The actual entry is
$$
 \mathcal K_\ell(i,j)=Q(F_{n-1-i},F_j).
$$
Terminal 7 exchanges the arguments of $Q$ before row reversal. Since $Q$ is symmetric on the whole kernel, it gives the identical table. The simultaneous induction gives $\mathcal K_\ell(i,i)=1$ and $\mathcal K_\ell(i,j)=0$ for $j<i$, including for the echelon basis obtained by the original elimination algorithm. Adding earlier monic basis elements does not affect these entries. In particular if one adds a least significant digit of rank $t=0,1,2$ in the alphabet, the new rank is $3i+t$. Blocks below the block diagonal vanish and each diagonal block is unit upper triangular. Equivalently $\mathcal K_{\ell+1}-\mathcal K_\ell\otimes I_3$ is strictly upper triangular. This last formulation is a consequence of the induction, not an assumption used to derive it.

There is also a dimension formula. For either terminal the normalized row certificates on rows $I,\ldots,J-1$ that give $[k=J]$ on input columns $0\le k\le J$ form an affine space of dimension $3n-1$. For terminal 4 the rows below $p$ are the reversal of a vector $G$ of degree $\le e_{\bar i}$. Orthogonality to the lowest input block says $G\in K$. On middle inputs of degree $\le e_i$ one needs
$$ (UF,G)+\nu(DF)=[x^{e_i}]F,$$
where $\nu$ uses $e_i$ rows. On $K$ up to degree $e_i$ this imposes exactly one coefficient equal to 1 on $G$, by the triangle rule. Hence $G$ has $2n-i-1$ free parameters. The equation for $\nu$ is then consistent by linear extension from the image. Its homogeneous space has dimension $e_i-((e_i+1)-(n+i+1))=n+i$, since $D$ strictly lowers degree and the truncated kernel has dimension $n+i+1$. Adding gives $3n-1$. For terminal 7 apply the same argument in the middle and highest blocks with $D$ replacing $B$, $E$ replacing $D$ and $B+W$ replacing $U$. On $K$ this uses the transpose of $Q$ and gives the same count.
