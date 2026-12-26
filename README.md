# A vertex congruence for modular inversions

**Manas Agarwal, with assistance from OpenAI Codex**

[Read the three-page preprint on Zenodo](https://doi.org/10.5281/zenodo.25671136) · [Download the standalone Lean file](https://zenodo.org/records/25671136/files/ModularInversions.lean?download=1)

Let $G_n$ consist of the integer points $(a,b)$ with $1\le a,b<n$ and $ab\equiv 1\pmod n$. Let $v(n)$ count the extreme points of their convex hull in the real plane, and let $\tau$ count positive divisors.

[Conjecture 18 of Khan, Shparlinski and Yankov](https://arxiv.org/pdf/0711.4100#page=27) predicts that for almost all $n$,

$$v(n)\equiv 2(\tau(n-1)-1)\pmod 4.$$

[Solution.lean](Solution.lean) proves this unconditionally. If $E(N)$ counts the failures with $2\le n<N$, then $E(N)/N$ tends to zero. The same file proves the shifted-square case and a specific exception at $294002$. No minimality claim is made.

## Proof

Khan, Shparlinski and Yankov observed the parity of the divisor count and the connection between $4\mid v(n)$ and vertices on the line $a+b=n$. They identified the rarity of those vertices as the missing step. I use a simpler question. How often does that line contain even one point of the graph?

For $n\ge3$, reflections in $a=b$ and $a+b=n$ preserve the graph and its convex hull. Exactly two vertices lie on $a=b$, the endpoints $(1,1)$ and $(n-1,n-1)$. Their midpoint is not extreme. The other diagonal has either no vertices or two opposite vertices. Off the diagonals, vertices come in orbits of size four. Thus a vertex on $a+b=n$ changes the residue of $v(n)$ from 2 to 0.

If $n-1$ is a square, then $n\mid x^2+1$ for $x=\sqrt{n-1}$. Otherwise $\tau(n-1)$ is even by pairing divisors. A failure then forces a vertex $(x,n-x)$, so again $n\mid x^2+1$. For $n=2$ take $x=1$.

Every such modulus avoids primes congruent to 3 modulo 4, since a square root of $-1$ modulo such a prime would have order four. Here is the elementary sieve used in the proof. Start with $m=1$, and write $\rho(m)=\varphi(m)/m$. Let $P$ consist of primes $p<4m$ congruent to 3 modulo 4 that do not divide $m$. In each reduced residue class modulo the odd number $m$, one representative in $[0,4m)$ is 3 modulo 4. It is divisible by some member of $P$. Counting multiples gives

$$\varphi(m)\le 4m\sum_{p\in P}1/p.$$

For $m'=m\prod_{p\in P}p$ the totient formula gives

$$\frac{\rho(m)}{\rho(m')}=\prod_{p\in P}(1-1/p)^{-1}\ge 1+\rho(m)/4.$$

If all the ratios stayed above a fixed $\eta>0$, each step would decrease the ratio by at least $\eta^2/4$, an impossibility. Thus $\rho(m)$ can be arbitrarily small. Every exceptional modulus is coprime to $m$, so for $N\ge m$ the number of exceptions below $N$ is at most $(\lfloor N/m\rfloor+1)\varphi(m)\le 2N\rho(m)$. This proves the density statement.

## Additional statements

For a graph point set $u=a$ and $w=n-b$. Then $uw=jn-1$ for an integer $j\ge1$. Minimizing $u+w$ maximizes $b-a$, so a unique minimizer is a vertex.

* For $n=s^2+1\ge3$, $u+w\ge 2s$ with equality only for $u=w=s$. This gives the second-diagonal vertex $(s,n-s)$. Both residues vanish since $\tau(s^2)$ is odd.
* For $n=294002$, $1955^2+1=13n$. Any tie or improvement on $(1955,292047)$ must have $u+w\le3910$ and $1\le j\le13$. The minimum factor sums for $jn-1$ in order are 294002, 15116, 176406, 4208, 490006, 11988, 2058014, 52312, 6318, 6524, 154022, 59856 and 3910. Only $u=w=1955$ works. The Lean proof checks the exclusion by a bounded enumeration of candidate factors. The vertex count is 0 modulo 4, but $542^2<294001<543^2$ forces the other side to be 2 modulo 4.

## Checking the proof

Use Lean 4.35.0 and the committed manifest, which pins Mathlib at v4.35.0. With elan and Git installed, run the following commands in the repository root.

~~~sh
lake exe cache get
lake build Solution
lake env leanchecker --verbose Solution
~~~

The three declarations in the namespace `ModularHulls` are `conjecture18`, `shifted_square` and `explicit_exception`. The final lines of the file print their dependencies. Only `propext`, `Classical.choice` and `Quot.sound` occur.

[Challenge.lean](Challenge.lean) is the separate statement file for [Comparator](https://github.com/leanprover/comparator). It deliberately leaves the three proofs as statement stubs. Building it produces three expected warnings. The proof file imports only Mathlib modules and Std, has no placeholders and does not import Challenge. [comparator.json](comparator.json) names the three corresponding declarations.

## Versions

In version 1.1 I revised the exposition, typesetting and the comments in the Lean source. The proof code is unchanged from the [commit submitted for verification](https://github.com/lostden/modular-inversions-lean/tree/c8c22dd3c6ffbbb577823635207fef41debefded). The [original preprint](https://doi.org/10.5281/zenodo.25670904) remains available.

## Authorship and scope

I chose the problem and used OpenAI Codex to develop the argument, write and check the Lean proofs, and prepare the note. The results have not been independently peer reviewed. This repository makes no claim of priority. See [formalization.yaml](formalization.yaml) for provenance. The Lean project is licensed under Apache-2.0.

M. R. Khan, I. E. Shparlinski and C. L. Yankov, [On the Convex Closure of the Graph of Modular Inversions](https://doi.org/10.1080/10586458.2008.10129021), *Experimental Mathematics* **17** (2008), 91–104. Conjecture numbering follows [arXiv:0711.4100, pp. 27–28](https://arxiv.org/pdf/0711.4100#page=27).
