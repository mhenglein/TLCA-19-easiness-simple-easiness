# Research state on 13 December 2026

## Simultaneous filter easiness

[The filter construction](Easy19/FilterSequence.lean) now satisfies every
equation for the Scott sequence in a single nontrivial EITT per target
sequence. This holds under both atomic rules. The construction also gives a
direct Lean proof for the individual witness M and any specified closed program
on all closed inputs. The graph and product results remain conditional.

This checkpoint updates the Lean proofs. The paper and archive describe the
previous edition. Publish the revised editable LaTeX and matching PDF on
GitHub main and verify the links at each paper update.

## Verified directly

Carraro and Salibra answered TLCA 19 in 2012. We verified two direct
constructions in Lean. The [original witness](paper/proof.md) is the small
fixed point $M=Y\Omega$. The [extension](paper/family.md) takes the fixed
point $C(P)=Y(\Omega\,P)$ for every closed $P$. In both formulas the Lean
term has already taken the first head step of Curry's $Y$.

- Both constructions give easy, unsolvable terms that fail simple easiness.
  The family uses one atom, a shorter equation and a five-value table. The
  six-value table still verifies $M$.
- Any requested type can be given to the whole family in one conservative
  extension. In one theory a single type separates $M$ and every $C(P)$ from $I$.
- The code $C$ preserves and reflects beta equality on closed terms. A fixed
  computable sequence of the codes admits arbitrary simultaneous closed targets
  in one consistent theory per target sequence. The proof uses eventual agreement
  of finite theories and has no graph-model or computability premise.

Lean 4.33.1, no external packages. The [clean run](results/replay.txt) audited
482 declarations in 27 modules, replayed each module, then replayed the
root and imports from an empty environment. All listed axiom sets are empty.
See the [internal reviews](reviews/README.md) and [finite checks](results/table.txt).

## External results and limits

- **Graph models.** Lean checks the orthogonal tests distinguishing all Scott
  numerals. Graph easiness of the same sequence uses Berline and Salibra's
  Theorem 37. [GraphInput](Easy19/Graph.lean) includes the graph-model existence
  step and the soundness and nontriviality of the resulting theories.
- **The published separation.** The particular nonempty beta-closed co-r.e.
  class of Carraro and Salibra has a [mathematical reconstruction](paper/reconstruction.md)
  and a conditional Lean proof. Its model construction, effective procedures and
  Visser input remain external. The explicit terms avoid that product downset
  by the published transfer from products to filter typings.

No external peer review or priority determination has taken place.
See [claims](research/claims.md), [route history](research/outline.md) and
[primary sources](sources/README.md).
