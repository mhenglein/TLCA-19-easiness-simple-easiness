# Research state on 13 December 2026

## Verified directly

The TLCA implication is false. The [closed witness](Easy19/Syntax.lean) is $D\,D$,
where $D=\lambda x.\Omega\,(x\,x)$. The Lean proof includes consistency,
unsolvability, the exact type and filter formulations, failure of exactness,
and a constructive method to obtain any single requested type. It also gives
a general obstruction and a separate EITT comparison against the identity.

Lean 4.33.1, no external packages. The [clean run](results/replay.txt) audited
259 declarations in 14 modules, replayed each module, then replayed the
root and imports from an empty environment. All listed axiom sets are empty.
The mathematical and Lean reviews were [independent internal checks](reviews/README.md).

## Published proof and limits

Carraro and Salibra already solved the problem. Their particular nonempty,
beta-closed co-r.e. family has a [mathematical reconstruction](paper/reconstruction.md)
and a conditional Lean proof. Its model construction, effective procedures and
Visser input are not formalized here. These are not dependencies of the explicit proof.
The filter-easiness corollary for $M$ uses the published model result for $\Omega$.
No external review, priority determination or release has taken place.

## Research record

See [claims](research/claims.md), [route history](research/outline.md) and
[primary sources](sources/README.md). A separate possible project is full verification
of the published family. A first step would formalize finitary membership proofs
and prove that retaining all tokens in a proof suffices for restriction and transfer.
