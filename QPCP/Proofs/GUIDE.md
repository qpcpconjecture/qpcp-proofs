# Reading the proofs of S116 and S121–S128

Each file below imports only `QPCP.Statements`. The **statement** links give the
exact hypotheses. The **proof** links jump to the exported theorems, which use
private lemmas defined earlier in the same files. The
[admission records](../../admissions/) trace the statements to the research
discussions and manuscripts. Several proofs adapt arguments from the
[Lean notes in discussion #383](https://github.com/qpcpconjecture/qpcp-proofs/discussions/383).
The files build without those notes.

For a short example, start with S128. For two uses of the same projection
inequality, compare S121 and S123. The results establish individual lemmas
about the quantum PCP problem. The conjecture remains open.

## S128 · Midpoint ratio

[Statement](../Statements.lean#L890) · [Proof](S128.lean#L48)

Write $x=\sqrt a$, $y=\sqrt b$ and $z=\sqrt{(a+b)/2}$. Rationalizing the
differences gives the identity $(y-z)/(y-x)=(y+x)/(2(y+z))$. For the lower bound
$1-1/\sqrt{2}$,
[`midpoint`](S128.lean#L7) proves $\sqrt{2}z\le y+(\sqrt{2}-1)x$.
Squaring both sides leaves the nonnegative difference
$2(\sqrt{2}-1)x(y-x)$. This also covers $a=0$, where the bound is sharp.
The proof only needs $0\le a<b$.

## S126 · Binary Hamming weight

[Statement](../Statements.lean#L870) · [Proof](S126.lean#L67)

If a square binary matrix never decreases Hamming weight, its kernel is
trivial. On a finite space, injectivity gives a preimage for every unit
vector. Each preimage is nonzero and has weight at most one, so it too is
a unit vector. [`permutation`](S126.lean#L34) shows that the preimages
have distinct indices. Reindexing the matrix-vector product then gives
the coordinate permutation on every input, including in dimension zero.

## S125 · Eigenvalues from orthonormal trials

[Statement](../Statements.lean#L856) · [Proof](S125.lean#L92)

[`trial_energy`](S125.lean#L79) expresses each trial in the eigenbasis
using $U^*$. For each eigendirection, sum the squared overlaps with all
$d$ trials. Bessel's inequality bounds each sum by one, and Parseval's
identity makes their total $d$. Among all such allocations, the first
$d$ eigenvalues have the least possible sum. [`fill`](S125.lean#L9)
proves this even for repeated eigenvalues. Bounding the last $d-j$ terms
from below by the term at index $j$ gives the individual and median bounds.

## S127 · Two reflections on three qubits

[Statement](../Statements.lean#L879) · [Proof](S127.lean#L103)

[`charSum`](S127.lean#L16) factors the Walsh character sum into three
one-bit sums. Both reflections preserve the subspace of vectors with
amplitude $a$ at zero and a common amplitude $b$ elsewhere. On this
subspace, one application of $V$ sends

$$
(a,b)\longmapsto ((a+21b)/8,(-3a+b)/8).
$$

Starting at $(1,0)$ gives first amplitude $1/8$. For the first amplitude
$a_n$ after $n$ applications, [`recurrence`](S127.lean#L70) gives
$4(a_{n+2}+a_n)=a_{n+1}$. The scaled amplitude $2\cdot4^n a_n$ is an
odd integer for every positive $n$. A return to the identity would make
that integer even.

## S122 · Ordered exponential filters

[Statement](../Statements.lean#L802) · [Proof](S122.lean#L181)

[`spec`](S122.lean#L80) applies the spectral theorem to one matrix at a
time. [`loss`](S122.lean#L144) uses the inverse of the first filter and
$1+t\le e^t$ to bound the energy retained after filtering by $A$.
[`chord`](S122.lean#L165) bounds the second exponential on the spectral
interval $[0,1]$ of $B$. Normalizing the intermediate vector lets the
proof use the assumed score inequality. The scalar estimate
[`one_block`](S122.lean#L9) combines the bounds without commuting the filters.

## S124 · Rank from low-cost supports

[Statement](../Statements.lean#L836) · [Proof](S124.lean#L277)

Choose a configuration where the initial vector has nonzero amplitude.
For each set in the family, flip its bits and keep only outputs that
differ from that configuration on the entire set. Ordering the pivots by
set size proves linear independence. [`commuteRaise`](S124.lean#L146)
uses `ActsOn` to show that a good row disjoint from the set kills its trial.

On the trial span, [`row_bound`](S124.lean#L32) bounds the total squared
norm contributed by a row's square root by the codimension of a subspace
it kills. Bad rows count against every trial. A good row counts only for
sets meeting its support. The resulting cost per trial is at most $d+v$.
The energy floor $\eta$ on the kernel of $Q$ then gives the rank bound.

## S123 · Exact restart energy

[Statement](../Statements.lean#L817) · [Proof](S123.lean#L345)

For projectors $A,B$ with $c=\lVert AB\rVert$,
[`pairBound`](S123.lean#L83) bounds twice the real inner product of
vectors in the two ranges by $c$ times the sum of their squared norms.
[`pairExact`](S123.lean#L106) constructs a pair attaining the bound.
Normalizing the sum of that pair gives the minimum energy $(1-c)/2$.

For $r$ copies, [`tpMul`](S123.lean#L236) factors the sums over strings,
and [`tpMono`](S123.lean#L259) replaces one positive factor at a time.
The resulting operator bound holds on every input, including entangled
vectors. A product of maximizers attains it. Substituting $c^r$ for $c$
gives the energy formula and its doubling rule.

## S121 · Sharp clock energy

[Statement](../Statements.lean#L782) · [Proof](S121.lean#L314)

Fix endpoint vectors $a,b$ and use the penalties
$\lVert x_0-a\rVert^2$ and $\lVert x_{n-1}-b\rVert^2$. Subtract
$(1-\cos w)$ times the mass from the chain energy. For $0<nw\le\pi/2$,
the minimum of this modified form is

$$
\frac{\sin w}{(1+\cos w)\sin(nw)}
\left(\cos(nw)(\lVert a\rVert^2+\lVert b\rVert^2)-2\operatorname{Re}\langle a,b\rangle\right).
$$

[`chainOpt`](S121.lean#L231) replaces the joining edge by two endpoint
penalties at a common midpoint. Completing a square in the midpoint
gives the formula by induction and constructs a minimizing history.

Set $c=\lVert QP\rVert$ and $w=\arccos(c)/n$. For $c<1$, the same
projection inequality used in S123 makes the expression nonnegative
for projected endpoints. An attaining pair makes it zero, and
[`massNe`](S121.lean#L284) proves that the constructed history has
nonzero mass. For $c=1$, a constant history in the common range
avoids division by zero.

## S116 · Positive-operator walk

[Statement](../Statements.lean#L666) · [Proof](S116.lean#L435)

[`mixReal`](S116.lean#L95) splits a real vector into its mean and its
centered part. The mixing hypothesis controls the centered part even
when the mixing parameter $\ell$ is zero. Applying the scalar estimate
to each real and imaginary coordinate yields a transition bound in terms
of the quadratic form

$$
W(x)=\ell\sum_i\lVert x_i\rVert^2+
\frac{1-\ell}{m}\left\lVert\sum_i x_i\right\rVert^2.
$$

Let $F_j$ apply the positive square root of $A_{ji}$ in block $i$, and
write $s_j=1-(1-\ell)b_j$. [`weightBound`](S116.lean#L284) gives
$W(F_j x)\le s_j\sum_i\lVert x_i\rVert^2$.
[`stepBound`](S116.lean#L299) then bounds the squared operator norm across
one transition by $s_js_{j+1}$. A quadratic discriminant argument avoids
division by a possibly zero score.

[`walkSucc`](S116.lean#L350) splits off the first vertex and checks the
matrix order. [`walkBound`](S116.lean#L377) iterates the estimate.
Each interior score occurs twice and each endpoint score once. The two
constant-vector estimates supply the remaining endpoint factors.
[`psdBound`](S116.lean#L41) converts the norm bound back to the stated
positive semidefinite inequality.

## Checking the proofs

Follow [the Linux reproduction guide](../../REPRODUCE.md) in a disposable
environment. From the checkout root, check a single module with

```sh
python3 -I scripts/sandbox_verify.py record --only QPCP.Proofs.S128
```

To check all nine in one run, supply a comma-separated list with no spaces.

```sh
python3 -I scripts/sandbox_verify.py record --only \
QPCP.Proofs.S116,QPCP.Proofs.S121,QPCP.Proofs.S122,QPCP.Proofs.S123,QPCP.Proofs.S124,QPCP.Proofs.S125,QPCP.Proofs.S126,QPCP.Proofs.S127,QPCP.Proofs.S128
```

The verifier replays the modules, checks their exports with an independent
kernel and compares them with the registered statements. A selected run
checks only the requested results and their dependencies. The
[public proof record](https://qpcpconjecture.github.io/qpcp-proofs/proofs.html)
comes from the full verification of the repository.
