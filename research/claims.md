# Claims and evidence

| Claim | Status | Evidence |
|---|---|---|
| C001. Easy does not imply simple easy. | Prior result, CS Theorem 8.3. Direct Lean verification with an explicit witness here. | [Original entry](https://tlca.di.unito.it/opltlca/opltlcasu26.html), [`problem19`](../Easy19/Separation.lean) |
| C002. The explicit term $M$ is closed, easy and unsolvable. | Constructive Lean proof. | [`omega_easy`](../Easy19/Parallel.lean), [`M_easy` and `M_unsolvable`](../Easy19/Fixed.lean) |
| C003. A forced old type outside the old generated filter obstructs simple easiness. | General criterion proved in Lean. | [`obstruction`](../Easy19/Types.lean), [`fixed_forces` and `Test.block`](../Easy19/Separation.lean) |
| C004. $M$ fails the exact type condition in both versions. | Constructive Lean proof for both quantifier orders. | [`old_gap`](../Easy19/Test.lean), [`all_readings`](../Easy19/Separation.lean), [`semantic_separation`](../Easy19/Filters.lean) |
| C005. $M$ can still acquire any requested type over any starting EITT. | Constructive Lean proof, extending the AL fresh-atom method. | [`conservative`](../Easy19/Fresh.lean), [`stronger`](../Easy19/Gain.lean) |
| C006. $M$ fails the universal bound by $I$. | Lean proof. Exclusion from the actual CS product uses CS Proposition 5.6 and Lemma 8.1. | [`outside_bound`](../Easy19/Comparison.lean), [details](../paper/gain.md) |
| C007. The CS product yields a nonempty beta-closed co-r.e. family. | Published result reconstructed in prose. Lean checks a conditional reduction. | [CS route](../paper/reconstruction.md), [`conditional`](../Easy19/Reconstruction.lean) |
| C008. $M$ is filter-easy. | Mathematical corollary using the published filter easiness of $\Omega$. The model existence step is external. | [Model-class argument](../paper/gain.md#5-a-consequence-for-classes-of-models) |
| C009. For every closed $P$, $Y(\Omega\,P)$ is easy and fails simple easiness. | Direct five-value proof. Includes unsolvability, both formulations, both theory variants and uniform type gain. | [Family](../Easy19/Family.lean), [test](../Easy19/Test.lean) |
| C010. The code preserves and reflects beta equality on closed inputs. | Constructive Lean proof by one unfolding and cancellation. | [`beta_iff`](../Easy19/Family.lean) |
| C011. A single type in one extension distinguishes $M$ and every code from $I$. | Constructive Lean proof. | [`uniform_outside`](../Easy19/Family.lean) |
| C012. An explicit easy sequence consists entirely of pairwise beta-distinct terms failing simple easiness. | Constructive Lean proof. The method of indexing an easy term goes back to Manzonetto and Salibra. | [`Sequence.separation`](../Easy19/Sequence.lean), [proof](../paper/family.md) |
| C013. Every graph web admits the displayed orthogonal tests for Scott numerals. | Constructive Lean proof. | [`Graph.orthogonal`](../Easy19/Graph.lean) |
| C014. The same sequence is graph-easy. | Mathematical corollary of Berline and Salibra, Theorem 37 in the HAL version. The theorem on realizing a sequence in a graph model remains external. | [`Graph.conditional`](../Easy19/Graph.lean), [prior work](../sources/README.md#prior-work-on-sequences) |

The work here combines the explicit witnesses, finite certificates, uniform
comparison, sequence and equality results. No priority or minimality claim is
made. The two external model arguments have separate inputs.
