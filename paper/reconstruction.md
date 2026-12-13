# How Carraro and Salibra obtain the separation

This is a reconstruction of the mathematics in [Carraro and Salibra (2012), sections 3–8](https://www.numdam.org/item/10.1051/ita/2012005.pdf).
Their argument proves more than bare existence. It yields a nonempty **co-r.e.** family,
meaning that one can enumerate its complement. The family is closed under beta conversion
between closed terms. Their proof does not select a particular small syntax tree.

## 1. Intersect two sets

Work on closed terms. Let $E$ be the easy terms. Let $I=\lambda x.x$ and define

$$
 X=\{t\mid \forall j,\ [t]_{P_j}\subseteq[I]_{P_j}\},
$$

where $P_j$ ranges over the canonical completions of finite partial reflexive information
systems. Each interpretation is a set of tokens. The condition is componentwise order in
the product. It makes sense without assuming that the product itself is a filter model.

- $E$ contains $\Omega$ by Jacopini's theorem. It is stable under beta conversion since
  adjoining convertible left sides generates the same congruence. To recognize failure,
  search in parallel through closed targets $N$ and finite equational proofs. Accept if
  $K=F$ follows from beta and $t=N$. This precisely detects collapse, so $E$ is co-r.e.
- $X$ contains $I$ and is stable under beta conversion by model soundness.
  Section 3 below explains its co-r.e. property.
- Visser's finite intersection theorem gives a member of $E\cap X$. For the closed-term
  version see [Berline, Manzonetto and Salibra, Definition 3.1 and Proposition 3.2](https://www.irif.fr/~gmanzone/papers/bms.pdf#page=5).
  Treating closed terms as a beta-closed subset of **all** terms would be wrong.
  An open term can erase a free variable. The complement of the intersection
  is the union of the two enumerable complements.

The remaining job is to explain why the inequality in $X$ reaches every relevant filter
model and excludes simple easiness for that same member.

## 2. Why finite components suffice

A web is a set of tokens with a finitary entailment relation $a\vdash b$ on finite
subsets. Assumptions entail their elements, and one can weaken, combine outputs
and cut. A point is a subset closed under entailment. An arrow token encodes
a finite input $a$ and finite output $b$. For a finite family of pairs, exponential
entailment of $(c,d)$ says

$$
 \bigcup\{b_i\mid c\vdash a_i\}\ \vdash\ d.
$$

A reflexive information system has a total coding of pairs by tokens that **reflects**
entailment into this exponential relation. A partial system has the same property where
its coding is defined. This reflection is what ensures that applying an abstracted
function returns the required result. See CS Definitions 4.1, 4.4, 5.2 and 5.4.

For a filter model, use types as tokens, $a\vdash b$ when $\bigwedge a\le\bigwedge b$,
and code $(a,b)$ by $(\bigwedge a)\to(\bigwedge b)$. Empty meet means top.
The order test for a meet of arrows below an arrow, called C3 in CS, is exactly
what is needed for reflection. The closed points are the filters. This is the
model-theoretic input of CS Theorem 3.7 and Proposition 5.6.

Now suppose $t$ has a token $\alpha$ that $u$ lacks in a full system $B$.

1. By the finitary interpretation rules in CS Proposition 5.7, membership of $\alpha$
   has a finite proof. Keep **all** tokens in that proof, including all input and output
   sets used in an arrow rule, and the tokens in its finite environments on relevant
   variables. Restrict entailment and the coding graph to these tokens. This gives a
   finite partial subsystem $A$. The proof replays in $A$. If needed, retain one
   additional token so the starting web is nonempty.
2. Complete $A$ in stages. For each pair of finite token sets not already coded,
   adjoin the pair itself as a fresh token. Retain old entailment. A new token can
   only be entailed if explicitly supplied. In the limit every pair has a code.
   For an old target code, reflection follows from the old part of the premises.
   For a new target code, the pair is among the premises, so reflection follows
   from reflexivity. Positive derivations in $A$ survive completion.
3. Map the completion back into $B$ by fixing old tokens and recursively coding
   a fresh pair's images in $B$. This preserves entailment and arrow coding, so
   it sends every finite membership proof to one in $B$ (CS Lemmas 6.2 and 6.5).
   If the completed component gave $u$ the token $\alpha$, so would $B$.
   This proves the required negative half too.

Thus every failed inclusion has a failed finite-completion component. The order of the
product is contained in the order of every relevant filter model (CS Theorem 6.6 and
Lemma 8.1). For $u=I$ there is no need to reason about arbitrary free environments.

## 3. How to enumerate failures of the bound

Enumerate finite tables for a web, entailment and a partial coding operation.
All structural checks are finite. Skip invalid encodings. Each completion has an
effective coding by old tokens and finite, well-founded pair trees.

For $I$, the generating arrows are exactly codes for pairs $(a,b)$ with $a\vdash b$.
A fresh token is in the interpretation precisely when its own pair passes this test.
For an old token, compute the old closure of the finite set of old codes of passing
pairs. These two tests decide identity membership uniformly in the finite table.

For any closed $t$, enumerate finite proofs of membership in the completed component.
Dovetail over component index, proof code and token. Report $t$ as soon as a proven
token fails the identity test there. Conversely each failure has such a finite witness.
This proves uniform enumerability of the complement of $X$.

**Two details of the printed proof.** Keeping whole proof supports in Section 2 covers
unused binder assumptions that a minimal support calculation might omit. Also on
[p. 312](https://www.numdam.org/item/10.1051/ita/2012005.pdf#page=22), the enumeration
uses $\lambda x y.x\,y$ as a default output. That term eta-contracts to $I$.
It is not a distinct beta-eta normal form to which Lemma 8.2 applies. The semidecision
above emits only actual failures, as in Lemma 7.3(iii). It needs no default pair and
works for trivial components too. These are local proof details. The negative answer
does not depend on that choice of default.

## 4. The contradiction for the same term

Choose $t\in E\cap X$. Assume it is simple easy. By Alessi and Lusin's model construction
(CS Theorem 3.9), some nontrivial EITT filter model identifies it with $K$.
The product bound transfers, giving $[K]=[t]\le[I]$ there.

CS Lemma 8.2 invokes Böhm separation. For this pair one can calculate directly.
In any such ordered model, application is monotone in the function. For arbitrary
points $x,y$, applying $K\le I$ first to $x$ and then to $y$ gives $x\le x\,y$.
Substitute $K$ for $x$ to obtain $K\le K\,y$ for every $y$. In particular,
$K\le K\,I$ gives $K\,x\le I$ for every $x$. Apply both sides to any $z$ to get
$x\le z$. This collapses the model. In Lean, `K_below_I_trivial` proves the type
version directly by arrow inversion.

There is a shorter ending. The transferred bound makes each type of $t$ a type of $I$
in **every** EITT. Use a nontrivial one-atom starting theory with $\top\not\le a$,
such as (2) of the [direct proof](proof.md). Ask for $\top\to a$. Exactness grants it.
The bound gives the same type to $I$, so $\top\le a$ by identity inversion.
Conservativity contradicts the old theory. This ending avoids the model-identification
theorem and general Böhm separation. It still uses the product bound to obtain the premise.

## 5. Formal boundary

The theorem `conditional` in [Reconstruction.lean](../Easy19/Reconstruction.lean)
checks how the published argument combines its inputs. Natural numbers index
the components and their tokens. The predicate `CoRE` requires a closed lambda
term that recognizes the complement on a fixed encoding of syntax.
The following hypotheses remain to be proved for this route.

| Input | What remains external for this proof route |
|---|---|
| `ProductInputs.beta` | Construct the enumerated models and prove their beta soundness. |
| `ProductInputs.trace` | Realize the finite restriction, completion, map back and filter representation in Lean. |
| `ProductInputs.effective` | Compile the uniform search from Section 3 into a recognizer on the specified quotation. |
| `easyCodes` | Compile the finite collapse-proof search into such a recognizer. |
| `visser` | Prove the closed-term intersection theorem for this coding, including closure under intersection. |

The code proves transfer from the trace, beta closure, both nonemptiness premises,
exclusion of identification with $K$, and the shorter ending. It does not instantiate
the above inputs or formalize the entire theory of reflexive information systems.
The original longer argument also uses the external implication from simple easiness
to a model identifying the term with $K$.

An empty axiom list for a conditional theorem does not discharge its arguments.
The explicit [`separation`](../Easy19/Separation.lean) and
[`Fresh.stronger`](../Easy19/Gain.lean) need none of these inputs.
The latter quantifies only over the two stated readings of the atomic comparison rule.
