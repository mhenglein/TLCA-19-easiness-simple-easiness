# Research state on 13 December 2026

## Main result

For every sequence of closed targets there is a **single nontrivial filter
model** giving exactly those values to the fixed Scott sequence $E_i$.
[The main Lean theorem](Easy19/FilterSequence.lean) includes a type that
separates $K$ and $F$ in this very model, under either atomic convention.
Every member is easy and filter-easy and fails simple easiness.
The terms are pairwise beta-inequivalent. The construction uses no hypothesis
of an external realization theorem or of computability of the assignments.

The [working paper](output/pdf/TLCA-19.pdf) leads with this theorem.
The [LaTeX](paper/TLCA-19.tex) and [BibTeX](paper/TLCA-19.bib) are the complete
[standalone source](output/TLCA-19-latex.zip). The [publication rules](AGENTS.md)
require every update to keep these files, the PDF and both archives together
on public main. See the [verification record](results/publication.md).

## Literature finding

The simultaneous equations follow from Alessi, Dezani-Ciancaglini and
Lusin (2004), Theorems 22 and 27. See [the review](sources/simultaneous.md)
and [the deduction](Easy19/Prior.lean). The direct proof constructs
its own model. The failure of simple easiness for those same terms
uses a separate fixed-point obstruction. Priority remains unsettled.

## Verified directly

Carraro and Salibra answered TLCA 19 in 2012. We verified two direct
constructions in Lean. The [original witness](output/pdf/TLCA-19.pdf#page=2) is the small
fixed point $M=Y\Omega$. The [extension](output/pdf/TLCA-19.pdf#page=8) takes the fixed
point $C(P)=Y(\Omega\,P)$ for every closed $P$. In both formulas the Lean
term has already taken the first head step of Curry's $Y$.

- Both constructions give easy, unsolvable terms that fail simple easiness.
  The family uses one atom, a shorter equation and a five-value table. The
  six-value table still verifies $M$.
- Any requested type can be given to the whole family in one conservative
  extension. In one theory a single type separates $M$ and every $C(P)$ from $I$.
- The code $C$ preserves and reflects beta equality on closed terms. A fixed
  computable sequence of the codes admits arbitrary simultaneous closed targets
  in one consistent theory per target sequence. The independent syntactic proof uses
  finite selectors and works for any finitely selectable input sequence.
- The [request lemma](Easy19/Assembly.lean) gives the exact filter of
  $\Omega$ for requests preserved by maps of presentations. It also proves
  filter easiness for $M$ and uniform evaluation of any fixed closed program
  on all family inputs via [the unindexed case](Easy19/FilterSequence.lean).
- The [old types](Easy19/Invariant.lean) are exactly those above top.
  The [five-value lower bound](Easy19/Minimum.lean) concerns only the stated
  certificate and its head equation. It does not address other proof methods.

Lean 4.33.1, no external packages. The [clean run](results/replay.txt) audited
504 declarations in 29 modules, replayed each module, then replayed the
root and imports from an empty environment. All listed axiom sets are empty.
See the [internal reviews](reviews/README.md) and [finite checks](results/table.txt).

## External results and limits

- **The ADL comparison.** `Prior.ADL22Omega` records the published
  realization theorem for the common head with its nontriviality argument.
  We prove continuity and the two conclusions from that input.
- **Graph models.** Lean checks the orthogonal tests distinguishing all Scott
  numerals. Graph easiness of the same sequence uses Berline and Salibra's
  Theorem 37. [GraphInput](Easy19/Graph.lean) includes the graph-model existence
  step and the soundness and nontriviality of the resulting theories.
- **The published separation.** The particular nonempty beta-closed co-r.e.
  class of Carraro and Salibra has a [mathematical reconstruction](output/pdf/TLCA-19.pdf#page=15)
  and a conditional Lean proof. Its model construction, effective procedures and
  Visser input remain external. The explicit terms avoid that product downset
  by the published transfer from products to filter typings.

The paper has not had external peer review.
See [claims](research/claims.md), [route history](research/outline.md) and
[primary sources](sources/README.md).
