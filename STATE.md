# Research state on 14 December 2026

## Verified

The [combined theorem](Easy19/FilterProblem.lean#L76) and its
[unconditional proof](Easy19/FilterSequence.lean#L69) separate two choices.
Fix either atomic rule and the same computable sequence of Scott codes $E_i$.

1. For every sequence of closed targets there is **one** countable EITT and
   a type belonging to $K$ but not $F$ in its filter model. All the equations
   $E_i=N_i$ hold there, in every filter environment. The targets may be
   noncomputable and may contain $\Omega$.
2. One starting theory and one requested type suffice to block exact
   extension at **every** index, independently of the targets. This rules
   out pointwise simple easiness and hence also a scheme. In fact
   [the same obstruction](Easy19/FilterSequence.lean#L28) covers any closed
   $t=_\beta\Omega\,P\,t$.

The terms are closed, unsolvable, easy, filter-easy and pairwise
$\beta$-inequivalent. Both proofs of the combined statement use the same
[Scott tests](Easy19/Readout.lean#L63). The direct proof builds models by
[finite labels](Easy19/Assembly.lean#L219). The [conditional proof](Easy19/Prior.lean#L244)
applies the assumed ADL realization theorem twice, once for constant functions
and once for Scott successor.

The [working paper](output/pdf/TLCA-19.pdf) gives the shorter proof on
[pages 7–9](output/pdf/TLCA-19.pdf#page=7). If $H$ is filter-easy, **every
closed beta fixed point of $H$** is filter-easy and fails simple easiness.
It suffices for failure that $H$ equal Scott successor in just one nontrivial
filter model of an EITT. Only an old arrow typing needs to survive extension.
See [the general proof](Easy19/Successor.lean#L53).

## What the other proofs add

- The [one-atom examples](output/pdf/TLCA-19.pdf#page=12) compute all old
  types of $M=Y\Omega$ and $C(P)=Y(\Omega\,P)$ in their test theories,
  using the terms after one head step. They give [further failed requests](Easy19/Invariant.lean).
  The [five-value minimum](Easy19/Minimum.lean) concerns only one certificate format.
- [Arbitrary type gain](output/pdf/TLCA-19.pdf#page=14) holds for $M$.
  For the family, one conservative extension gives the requested type to
  every $C(P)$ at once. A common type distinguishes them from $I$ in one
  theory. The code [preserves and
  reflects beta equality](Easy19/Family.lean) on closed inputs.
- [Finite selectors](Easy19/Sequence.lean#L189) suffice for syntactic
  consistency. [One closed program](Easy19/FilterSequence.lean) can also be
  evaluated on every closed input in a common filter model.

## Credit and limits

[Carraro and Salibra](https://doi.org/10.1051/ita/2012005) solved TLCA 19
in 2012. Their selected terms lie below the identity and cannot serve as
these filter-easy witnesses. The [product reconstruction](output/pdf/TLCA-19.pdf#page=16)
and the [graph corollary](Easy19/Graph.lean#L130) have explicit external inputs.

The [2004 result](sources/simultaneous.md#why-the-2004-theorem-suffices)
of Alessi, Dezani-Ciancaglini and Lusin supplies the models for simultaneous
assignment. The proof of failure uses a separate argument about exactness.
**Priority remains open** for the combination and for the fixed-point criterion.

## Open question

For every [finitely selectable](Easy19/Sequence.lean#L140) sequence of
closed inputs $P_i$ and every sequence of closed targets $N_i$, is there a
**countable EITT** with $[K]\ne[F]$ and $[C(P_i)]=[N_i]$ for all $i$?
Can one isolate each input against the whole tail, or construct a model
without doing so? Finite selection controls only a prefix. [Compactness for
a broader model class](sources/simultaneous.md#other-routes-and-their-limits)
does not by itself give such a presentation.

## Evidence

The [clean Lean 4.33.1 run](results/replay.txt) checked 535 declarations in
30 modules, empty axiom sets, the signatures of conditional results and both
kernel replays. The [internal reviews](reviews/README.md), [two table calculations](results/table.txt),
[build record](results/publication.md) and [issue #1](https://github.com/mhenglein/TLCA-19-easiness-simple-easiness/issues/1)
record the checks. This is a local working revision with no external peer review.

[Reproduce](README.md#reproduce) · [Claims](research/claims.md) · [Route history](research/outline.md) · [Sources](sources/README.md)
