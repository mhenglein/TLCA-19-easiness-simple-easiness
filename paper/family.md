# Why every member fails simple easiness

For any closed lambda term $P$, define

$$
  D_P=\lambda x.\Omega\,P\,(x\,x),\qquad C(P)=D_P\,D_P.
$$

This is Curry's $Y(\Omega\,P)$ after one head step. All the $C(P)$ are
filter-easy, unsolvable and fail simple easiness. We prove the shared
obstruction, then give an independent syntactic argument for sequences
that admit finite selection.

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

### Every old type and a larger class of blocked requests

In fact the certificate gives the **whole** old filter. If $m$ belongs to
the interpretation of $T$, then $\top\le T$. Induct on $T$. The atom case
is impossible. In the arrow case $T=U\to V$, use $z\in U$ and $m\cdot z=m$
to infer $m\in V$. Induction gives $\top\le V$, whence
$\top\le\top\to\top\le U\to V$. Top and intersection are immediate. By
soundness of the table and universal typing,

$$
              C(P):T\quad\Longleftrightarrow\quad\top\le T.
$$

The same proof works in the six-value test for the individual witness $M=Y\Omega$.

Here is a general consequence. Suppose a term has precisely this old filter
and, in every conservative extension, type $A$ forces type $B$. For any
request $Z\le A$, exactness would give the term $Z$, hence $A$, hence $B$.
Some old type $T$ of the term would then satisfy $T\cap Z\le B$. Reflect this
inequality to the old theory. Since $\top\le T$, we obtain $Z\le B$.
Thus **every** $Z\le A$ with $Z\not\le B$ is blocked.

For our family take $A=a$, $B=b$. One strictly stronger blocked request is
$Z=a\cap(b\to a)$. The value $d$ satisfies $Z$ but fails $b$.
To prove strictness, first $b\not\le a$ since $o$ satisfies just the former.
If $a\le b\to a$, then $a\to b\le b\to a$. The test $O(b,\langle\{\top\}\rangle)$
from the preceding part accepts $a\to b$ vacuously. Hence it accepts $b\to a$,
forcing $\top\le a$, contradicted by $m$. So $a\not\le Z$.

### Why five values are necessary for this certificate

Fix the certificate format used above. Write $o=d\cdot d$ and $h=o\cdot z$.
Assume the two constant rows for $z,m$, with $z\in a$ and $m\notin a$,
the atom equation, $d\in a$ and $d\notin b$, the diagonal row
$d\cdot y=y\cdot y$, the row $f\cdot y=h\cdot(y\cdot y)$, and $f\cdot f=m$.
These hypotheses force $d,o,f,m,z$ to be pairwise distinct.

- The atom equation gives $o\in b$ and hence $h\in a$. Both $d,z$ belong to
  $a$, but only $z$ belongs to $b$. Also $m$ belongs to neither.
  If $o=z$, then $h=z$ and $m=f\cdot f=z$, impossible.
- If $f=d$, then $m=o$. If $f=o$, then $f\in b$, so $m=f\cdot f\in a$.
  If $f=z$, then $m=z$. All three are impossible.
- Finally $o\cdot o\in a$ because $o\in b$. As $h\in a$,
  $f\cdot o=h\cdot(o\cdot o)\in b$. This excludes $f=m$.

The displayed table attains the bound. This calculation leaves open what
other proof methods or other certificate formats can achieve.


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

The same proof applies whenever a closed sequence $P_i$ is **finitely
selectable**. This means that for every closed target sequence $N$ and
every $k$, some closed selector $G$ satisfies $G\,P_i=_\beta N_i$ for all
$i<k$. The lookups above verify this condition for Scott numerals.

For an easy head $H$ define $p\equiv q$ when, for some $k$, **every**
selector $G$ for that prefix makes $p=q$ derivable in beta with $H=G$.
Every longer selector still works for the shorter prefix. This relation
contains beta and is closed under substitution and congruence. For rules
with two premises take the sum of their thresholds. A derivation of $K\equiv F$
would give a finite threshold. Selectability supplies a selector at that
threshold, contradicting easiness of $H$. The relation contains every
$H\,P_i=N_i$ with threshold $i+1$. No infinite choice of selectors is needed.


Now set $H=\Omega$, $P_i=s_i$ and use targets $\lambda x.N_i$. In the resulting theory,

$$
 C(s_i)=\Omega\,s_i\,C(s_i)=(\lambda x.N_i)\,C(s_i)=N_i.
$$

Distinct indices give beta-inequivalent terms. Assign $K$ to one index and
$F$ to the other. Beta equality would collapse that consistent theory.
The independent assignment theorem concerns this selected sequence. Arbitrary
closed inputs can repeat a beta class, so the same freedom cannot hold at
every pair of inputs. The generalization to finitely selectable sequences
proves syntactic easiness. The simultaneous filter theorem uses the additional
type tests for Scott numerals.

### A different assignment with three targets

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

### How the results fit together

The direct filter construction, finite selection and the graph argument
apply to the same explicit sequence. Only the graph assertion here requires
an external model-existence theorem. The product construction of Carraro and
Salibra yields terms below the identity in all relevant filter models.
The [uniform comparison](gain.md#4-a-different-test-from-the-published-one)
excludes our terms from that particular class.
