# An easy sequence with no simple easy member

For any closed lambda term $P$, define

$$
  D_P=\lambda x.\Omega\,P\,(x\,x),\qquad C(P)=D_P\,D_P.
$$

This is Curry's $Y(\Omega\,P)$ after one head step. Every $C(P)$ is easy,
unsolvable and fails simple easiness. Two further properties make the family useful.

- **Equality is preserved and reflected.** For closed $P,Q$,
  $C(P)=_\beta C(Q)$ exactly when $P=_\beta Q$.
- **A sequence can receive independent answers.** For the Scott numerals $s_i$
  below and any sequence of closed targets $N_i$, a single consistent theory
  satisfies $C(s_i)=N_i$ for every $i$. The targets need not be computable.

The direct Lean proofs use no external theorem. The graph-model corollary in
Section 4 uses a published theorem.

## 1. A smaller type test

Unfold once to obtain $C(P)=_\beta\Omega\,P\,C(P)$. For any closed $N$,
Jacopini's consistent equation $\Omega=\lambda p\,x.N$ yields $C(P)=N$ for
**all** closed $P$. The head $\Omega$ cannot reduce to a lambda or variable.
The same confluence argument as for $M$ excludes a head normal form.

Use a single atom with $a\sim a\to b$ and $b=\top\to a$. Thus $\Delta:a$,
$\Omega:b$, and $\Omega\,P:a$ for every $P$, since $P:\top$. Unfolding $a$
gives $\Omega\,P:a\to b$. All these derivations survive in any conservative
extension. By the [fixed-point argument](proof.md#3-a-criterion-for-failure-of-exactness),
granting $C(P):a$ also grants $C(P):b$.

Here is the entire five-value certificate for the missing old consequence.

| · | d | o | f | m | z |
|---|---|---|---|---|---|
| d | o | d | m | m | z |
| o | d | d | d | d | d |
| f | d | o | m | m | z |
| m | m | m | m | m | m |
| z | z | z | z | z | z |

Interpret $a$ by $\{d,z\}$. The rows sending everything into $a$ are $o,z$.
The rows sending $a$ into $\{o,z\}$ are $d,z$. This verifies the equation.
As in the [direct proof](proof.md), every type contains $z$ and any type
containing $m$ contains all five values.

We can bound an **arbitrary** subterm by $z$, since this assertion holds for
every one of its typings. The table gives $d\cdot y=y\cdot y$ and
$f\cdot y=d\cdot(y\cdot y)$ for each $y$. So $\Delta$ has certificate $d$,
$\Omega$ has $o$, and $\Omega\,P$ has $o\cdot z=d$. This gives $D_P$ the
certificate $f$ and $C(P)$ the certificate $m$. For every old type $B$ of
$C(P)$, the value $d$ belongs to $B\cap a$ but lies outside $b$. Exactness
fails at the same old request for all inputs.

One conservative extension can still give the whole family any requested type
$Z$. Apply the [fresh-atom construction](gain.md) to give $\Omega$ the type
$\top\to\top\to Z$. Now $\Omega\,P:\top\to Z$ for every $P$, so $C(P):Z$.

## 2. What the input controls

Ordinary beta reduction preserves an application headed by $\Omega$. A step
can reduce its arguments, and the redex in $\Omega$ returns $\Omega$ itself.
Consequently, if $C(P)=_\beta C(Q)$, unfold both sides once and take a common
reduct of $\Omega\,P\,C(P)$ and $\Omega\,Q\,C(Q)$. Its first argument is a
common reduct of $P$ and $Q$. The converse is congruence. Thus a decision
procedure for beta equality restricted to this family would decide it for
all closed terms. No assumption of normalization enters the argument.

A different equality holds **in an extended theory**. For every closed $G$,
the single consistent equation $\Omega=\lambda p\,x.G\,p$ implies $C(P)=G\,P$
for every closed $P$. For example, take $G=\lambda p.p\,K\,F$. This gives
$C(K)=K$ and $C(F)=F$ simultaneously. Replacing $K,F$ in the body of $G$ by
arbitrary closed $U,V$ gives $C(K)=U$ and $C(F)=V$.

## 3. Independent choices at infinitely many positions

Use $s_0=\lambda z\,s.z$ and $s_{i+1}=\lambda z\,s.s\,s_i$. For an easy $H$,
the sequence $H\,s_i$ is easy in the sense of
[Berline and Salibra](https://doi.org/10.1016/j.tcs.2005.11.005).
We adapt the finite selection argument in
[Manzonetto and Salibra, Lemma 5](https://www.irif.fr/~gmanzone/papers/mfcs08.pdf)
to Scott numerals and give an explicit consistent relation.

Fix a sequence $N$ of closed terms. Define $R_0(N)=I$ and

$$
 R_{k+1}(N)=\lambda n.n\,N_0\,R_k(N'),\qquad N'_i=N_{i+1}.
$$

Induction gives $R_k(N)\,s_i=_\beta N_i$ whenever $i<k$. For example,
$R_2(N)\,s_1$ reduces to $R_1(N')\,s_0$ and then to $N_1$.

Let $T_k$ be the consistent theory adding $H=R_k(N)$. Declare two terms
equal if they are equal in **every sufficiently late** $T_k$. This relation
contains beta, respects substitution and is a congruence. For any two
premises, the sum of their two thresholds suffices. No $T_k$ identifies
$K,F$, so neither does this relation. It contains every $H\,s_i=N_i$
from threshold $i+1$ onwards. This avoids any need for nested theories,
a compactness theorem or a computable infinite list of answers.

Now set $H=\Omega$ and use targets $\lambda x.N_i$. In the resulting theory,

$$
 C(s_i)=\Omega\,s_i\,C(s_i)=(\lambda x.N_i)\,C(s_i)=N_i.
$$

Distinct indices give beta-inequivalent terms. Assign $K$ to one index and
$F$ to the other. Beta equality would collapse that consistent theory.
The independent assignment theorem concerns this selected sequence. Arbitrary
closed inputs can repeat a beta class, so the same freedom cannot hold at
every pair of inputs.

### Worked example

Choose $K$ at position zero, $F$ at position one and $I$ everywhere else.
A single consistent theory then gives $C(s_0)\,U\,V=U$,
$C(s_1)\,U\,V=V$ and $C(s_i)\,U=U$ for $i\ge 2$. Each of those terms
$C(s_i)$ fails the exact type request in Section 1.

## 4. A graph-model corollary for the same numerals

Graph easiness asks for a model of a specific kind for every sequence of
targets. The syntactic consistency argument alone gives no such model.
Here we can use a separate result of Berline and Salibra because the
numerals have tests that distinguish them in every graph web.

A graph web codes a finite set $A$ and an element $x$ by an injective
pairing $p(A,x)$. Fix any element $d$. Construct the following tests.

$$
 e_0=p(\{d\},p(\varnothing,d)),\qquad
 e_{i+1}=p(\varnothing,p(\{p(\{e_i\},d)\},d)).
$$

For **every** such pairing, $e_i$ belongs to the interpretation of $s_j$
exactly when $i=j$. To see this, membership at the token $p(A,x)$ of an
abstraction tests its body at $x$ with the bound variable interpreted by $A$.
The zero test gives the first variable $\{d\}$ and the second the empty set.
It accepts zero and rejects all successors. A successor test gives the first
variable the empty set, excluding zero. The second variable gets just the
token $p(\{e_i\},d)$. Applied to $s_j$, this yields $d$ exactly when $s_j$
contains $e_i$, by injectivity of $p$. Induction proves the claim.

For example, $e_1$ tests a successor whose predecessor passes $e_0$.
It accepts $s_1$, rejects $s_0$ immediately and rejects $s_2$ because $e_0$
fails on $s_1$.

The expressions for $e_i$ are finite symbolic trees **before** substituting
$p$. They form an orthogonal system of representatives for the empty partial
pair in [Berline and Salibra, Definitions 32–33](https://hal.science/hal-00003751v2/document).
Their Theorem 37 gives graph easiness of $\Omega\,s_i$. Apply it to targets
$\lambda x.N_i$. The same graph model then realizes all equations
$C(s_i)=N_i$. Thus a graph-easy sequence can consist entirely of terms that
fail simple easiness.

Lean checks the [token calculation](../Easy19/Graph.lean) and the
[transfer to fixed points](../Easy19/Sequence.lean). The existence of the
graph model and the usual soundness and nontriviality of its theory remain
explicit in `GraphInput`. Neither enters the syntactic sequence theorem.

### What the two arguments establish

The sequence construction uses the finite selection method of Manzonetto
and Salibra. The graph argument uses the general theorem of Berline and
Salibra. Both apply here to the **same** explicit terms that fail the same
one-atom exactness test. The product construction of Carraro and Salibra
instead yields terms below the identity in all relevant filter models.
The [uniform comparison](gain.md#4-a-different-test-from-the-published-one)
excludes our terms from that particular class. No priority claim is made.
