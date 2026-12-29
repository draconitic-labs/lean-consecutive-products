# Choosing a sequence one window at a time

Write $[u,v)$ for an interval of indices. Products of nonempty disjoint intervals suffice. Indeed, the sequence will be strictly increasing with every term at least two. Proper containment strictly increases the product, and in the remaining case of overlap we can cancel the common factors.

Suppose the left interval has length $k$ and the right interval has length $\ell$. Equality requires $k>\ell$, by termwise strict increase. We use different tests for short and long right intervals.

## Leaving room for choices

Take the initial start sufficiently large. For an integer start $y$ put

$$
h=h(y)=\max\{j:2^{j^4}\le y\},\qquad M=M(y)=h^{10}.
$$

We work in the window $[y,y+M)$. For $y\le x\le 2y$ we have $h\le h(x)\le h+1$. In all the estimates below $y$ eventually exceeds any fixed power of $h$.

Keep as candidates the integers in this window with a prime divisor greater than $M$. Such a prime divides only one number in the window. To see that there are $M-o(M)$ candidates, temporarily remove one position of maximum $p$-adic valuation for each prime $p\le M$. For each remaining integer, its $p$-part divides the distance to the removed position for $p$. On either side of that position the distances are distinct and at most $M$. Consequently the product of all remaining noncandidates divides $(M!)^2$. Their count is at most $2M\log M/\log y$. The number removed was at most $\pi(M)=o(M)$, by the Chebyshev estimate.

Divide the candidates in order into groups of $h+1$ and discard any incomplete last group. Keep one of the first two candidates of each group and all of its last $h-1$ candidates. Write $m=m(y)$ for the number retained. Then $m/M\to 1$, and every $h$th position, starting at the first, gives a choice. A word of bits records these choices.

A product over a particular interval determines its visible bits when the factors outside that window are fixed. Cancel common factors. If a bit differs, one product contains a private prime from a candidate absent from the other product. This also explains why occurrences of such a prime in other windows cause no difficulty.

## The test for short intervals

We have a committed prefix and a pending window at $y$. If the prefix is nonempty, its last $h^8$ terms are all at least $y/2$. This will hold because the previous start is at least $y/2$ and its window contributes at least $h^8$ terms.

Try consecutive starts $x$ for the following window, beginning at $y+M$. Reject $x$ if a block of the prefix with length $k$ and product $W$ satisfies

$$
 y^a x^b\le W\le (y+M)^a (x+M(x))^b,
 \qquad b\ge1,\quad 0\le a,\quad a+b=\ell<h^3,\quad k>\ell .
$$

Choose the first start that passes. We show below that $x\le 2y$.

Suppose a collision ends in the new window at $x$ and $\ell<h^3$. The right block lies in the last two windows. Its product is at most $(3y)^\ell$, so $2^k\le (3y)^\ell$ and $k\le h^8$. The first term $v$ on the left satisfies $v^{\ell+1}\le (3y)^\ell$. Since $y>2\cdot 6^\ell$ for large $y$, this forces $v<y/2$. The left block must therefore lie wholly in the committed prefix. Its product would have caused rejection. When both blocks lie in the initial window, the bound on $v$ alone rules out a short collision.

### Counting rejections

Include the possibility of an unfinished search. Up to a cutoff $X$ put $H=h(X)$. Charge each rejected start to the starting index $u$ of a witnessing prefix block and its three parameters $k,a,b$. For such a witness we have

$$
 2^k\le (2X)^\ell,\qquad (u+1)^{\ell+1}\le (2X)^\ell .
$$

It follows that $k\le H^8$, $a,b<H^3$ and $2^H(u+1)\le 2X$. For the last bound use $H(\ell+1)\le H^4$.

Two starts $x_1\le x_2$ with the same charge have the same $W$ because the sequence grows only by appending. Their respective pending starts satisfy $y_1\le y_2$. The lower product bound at the second and the upper bound at the first give

$$
 \frac{x_2}{x_1}
 \le \left(\frac{x_2}{x_1}\right)^b
 \le \left(1+\frac{2M(x_1)}{x_1}\right)^\ell
 \le 1+\frac{4\ell M(x_1)}{x_1}.
$$

Here $x_1\le 2y_1$, and $(1+t)^j\le 1+2jt$ for $t\ge0$ and $jt\le 1/2$, by the reciprocal form of Bernoulli's inequality. The diameter within one charge is less than $H^{15}$. Counting the charges gives the deliberately loose upper bound $2XH^{30}/2^H=o(X)$ for the number skipped. In particular a search cannot reject every integer from $y+M$ up to $2y-1$.

## The word test

We now know $x$ and both sets of candidates. Consider a pair of disjoint blocks in the prefix followed by these two windows. Write $a,b$ for the number of positions of the right block in the windows at $y,x$ respectively. We choose the word at $y$ to exclude every collision satisfying

$$
 a\ge4h^2,\qquad a\ge8b,\qquad
 \ell\le h^{20}\ \text{or}\ a\ge h^8 .
$$

The exclusion must hold for every future word at $x$.

For fixed endpoints the right block sees $r\ge a/h-1$ variable positions at $y$ and $q\le b/h+1$ at $x$. The left block cannot reach the window at $x$. After fixing the other bits at $y$ and those $q$ bits at $x$, the private prime argument leaves at most one choice for the $r$ bits. At most a fraction $2^{q-r}$ of the words at $y$ can therefore fail for these endpoints.

* If $a\ge h^8$ then $r-q\ge100h^4$. All terms through the two windows are at most $3y$, so the number of endpoint quadruples is at most $(3y+1)^4\le2^{72h^4}$.
* If $\ell\le h^{20}$ then $r-q\ge h$. We need only count endpoints that could give equality. The right block meets the pending window, so there are fewer than $h^{21}$ choices each for its starting position and its length. The left length is at most $h^{25}$ since $2^k\le (3y)^\ell$. If the left block ends inside the pending window, there are at most $M$ possible endpoints. Otherwise it lies in the prefix. For fixed right endpoints, right products from different words vary by a factor at most
  $$(1+M(x)/y)^\ell \le 1+2\ell M(x)/y.$$
  Prefix products of the same length with starts separated by $\Delta$ grow by a factor at least $1+\Delta/y$, using just their first terms. Thus for fixed $k$ the possible prefix endpoints have diameter at most $2\ell M(x)<h^{34}$. Recording the exclusive upper endpoint of the left block modulo $h^{34}$ and its excess beyond the prefix length (zero if inside) suffices. The bound used in Lean is $h^{113}$ quadruples.

The combined bad fraction is at most $2^{-28h^4}+h^{113}2^{-h}<1$ for sufficiently large $h$. Choose a surviving word, append its terms, and carry $x$ forward as the next pending start.

## Passing to the limit

Consider a right block ending in the window at $x$ after the window at $y$. For $\ell<h^3$ the short test applied. Otherwise, if $a\ge8b$, then $a\ge4h^2$. A smaller value of $a$ could not exhaust the window at $y$, so $\ell=a+b<h^3$. If $\ell>h^{20}$ then the block exhausts that window, hence $a\ge h^8$. The word at $y$ excluded this case.

If $a<8b$, then $b\ge4h(x)^2$ by the same length argument. If $\ell>h(x)^{20}$, then $a=m(y)$ and $b>m(y)/8\ge h(x)^8$. Thus the test at $x$, with no positions used in the following window, excludes the collision. For a right block in the first window use the initial short estimate or the word test there. Each finite pair of blocks eventually belongs to a committed prefix.

Finally, the gaps contribute $o(X)$ omitted integers through $X$, the fractional loss inside complete windows tends to zero, and a last partial window costs at most $h(X)^{10}=o(X)$. More explicitly, for every positive integer $K$ the count $A(X)$ of retained terms below $X$ eventually satisfies

$$
 K X \le K A(X)+4X .
$$

This is [the cutoff estimate in Lean](Blocks/Loss.lean#L97). Letting $K$ grow gives natural density one.
