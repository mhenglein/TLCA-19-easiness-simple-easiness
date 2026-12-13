# Claims and evidence

| Claim | Status | Evidence |
|---|---|---|
| C001. Easy does not imply simple easy. | Prior result, CS Theorem 8.3. Direct Lean verification with an explicit witness here. | [Original entry](https://tlca.di.unito.it/opltlca/opltlcasu26.html), [`problem19`](../Easy19/Separation.lean) |
| C002. The explicit term $M$ is closed, easy and unsolvable. | Constructive Lean proof. | [`omega_easy`](../Easy19/Parallel.lean), [`M_easy` and `M_unsolvable`](../Easy19/Fixed.lean) |
| C003. A forced old type outside the old generated filter obstructs simple easiness. | General criterion proved in Lean. | [`obstruction`](../Easy19/Types.lean), [`fixed_forces`](../Easy19/Separation.lean) |
| C004. $M$ fails the exact type condition in both versions. | Constructive Lean proof for both quantifier orders. | [`old_gap`](../Easy19/Test.lean), [`all_readings`](../Easy19/Separation.lean), [`semantic_separation`](../Easy19/Filters.lean) |
| C005. $M$ can still acquire any requested type over any starting EITT. | Constructive Lean proof, extending the AL fresh-atom method. | [`conservative`](../Easy19/Fresh.lean), [`stronger`](../Easy19/Gain.lean) |
| C006. $M$ fails the universal bound by $I$. | Lean proof. Exclusion from the actual CS product uses CS Proposition 5.6 and Lemma 8.1. | [`outside_bound`](../Easy19/Comparison.lean), [details](../paper/gain.md) |
| C007. The CS product yields a nonempty beta-closed co-r.e. family. | Published result reconstructed in prose. Lean checks a conditional reduction. | [CS route](../paper/reconstruction.md), [`conditional`](../Easy19/Reconstruction.lean) |
| C008. $M$ is filter-easy. | Mathematical corollary using the published filter easiness of $\Omega$. The model existence step is external. | [Model-class argument](../paper/gain.md#5-a-consequence-for-classes-of-models) |

The local contribution is the explicit proof, the finite certificate, the stronger
type-gain comparison and their implementation. No priority, minimality or publication
claim is made. The two proof routes have different witnesses and different dependencies.
