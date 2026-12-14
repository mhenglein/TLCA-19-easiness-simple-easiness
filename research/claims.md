# Claims and evidence

| Claim | Status | Evidence |
|---|---|---|
| C001. Easy does not imply simple easy. | Prior result, CS Theorem 8.3. Direct Lean verification with an explicit witness here. | [Original entry](https://tlca.di.unito.it/opltlca/opltlcasu26.html), [`problem19`](../Easy19/Separation.lean) |
| C002. The explicit term $M$ is closed, easy and unsolvable. | Constructive Lean proof. | [`omega_easy`](../Easy19/Parallel.lean), [`M_easy` and `M_unsolvable`](../Easy19/Fixed.lean) |
| C003. A forced old type outside the old generated filter obstructs simple easiness. | General criterion proved in Lean. | [`obstruction`](../Easy19/Types.lean), [`fixed_forces` and `Test.block`](../Easy19/Separation.lean) |
| C004. $M$ fails the exact type condition in both versions. | Constructive Lean proof for both quantifier orders. | [`old_gap`](../Easy19/Test.lean), [`all_readings`](../Easy19/Separation.lean), [`semantic_separation`](../Easy19/Filters.lean) |
| C005. $M$ can still acquire any requested type over any starting EITT. | Constructive Lean proof, extending the AL fresh-atom method. | [`conservative`](../Easy19/Fresh.lean), [`stronger`](../Easy19/Gain.lean) |
| C006. $M$ fails the universal bound by $I$. | Lean proof. Exclusion from the actual CS product uses CS Proposition 5.6 and Lemma 8.1. | [`outside_bound`](../Easy19/Comparison.lean), [details](../output/pdf/TLCA-19.pdf#page=14) |
| C007. The CS product yields a nonempty beta-closed co-r.e. family. | Published result reconstructed in prose. Lean checks a conditional reduction. | [CS route](../output/pdf/TLCA-19.pdf#page=16), [`conditional`](../Easy19/Reconstruction.lean) |
| C008. $M$ is filter-easy. | Direct Lean proof via [`Simultaneous.original`](../Easy19/FilterSequence.lean). Apply the constant-function argument to the model in the proof of AL Theorem 3.5 and AL Theorem 4.5. | [Model-class argument](../output/pdf/TLCA-19.pdf#page=8) |
| C009. For every closed $P$, $Y(\Omega\,P)$ is easy and fails simple easiness. | Direct five-value proof. Includes unsolvability, both formulations, both theory variants and uniform type gain. | [Family](../Easy19/Family.lean), [test](../Easy19/Test.lean) |
| C010. The code preserves and reflects beta equality on closed inputs. | Constructive Lean proof by one unfolding and cancellation. | [`beta_iff`](../Easy19/Family.lean) |
| C011. A single type in one extension distinguishes $M$ and every code from $I$. | Constructive Lean proof. | [`uniform_outside`](../Easy19/Family.lean) |
| C012. An explicit easy sequence consists entirely of pairwise beta-distinct terms failing simple easiness. | Constructive Lean proof. The method of indexing an easy term goes back to Manzonetto and Salibra. | [`Sequence.separation`](../Easy19/Sequence.lean), [proof](../output/pdf/TLCA-19.pdf#page=11) |
| C013. Every graph web admits the displayed orthogonal tests for Scott numerals. | Constructive Lean proof. | [`Graph.orthogonal`](../Easy19/Graph.lean) |
| C014. The same sequence is graph-easy. | Mathematical corollary of Berline and Salibra, Theorem 37 in the HAL version. The theorem on realizing a sequence in a graph model remains external. | [`Graph.conditional`](../Easy19/Graph.lean), [prior work](../sources/README.md#prior-work-on-sequences) |
| C015. A certified term has exactly the types above top in its one-atom test. | Lean proves both directions. | [`old_types`](../Easy19/Invariant.lean) |
| C016. If type $A$ forces $B$ and all old types are top-equivalent, no request $Z\le A$ with $Z\not\le B$ can be exact. | Lean includes a strictly stronger example. | [`exact_consequence`, `request_strict`](../Easy19/Invariant.lean) |
| C017. Five values are necessary and sufficient for the unary certificate with $h=(d\,d)\,z$. | Lean checks the lower bound and the five-constructor table. No bound on other proof methods. | [`five_necessary`](../Easy19/Minimum.lean), [`Unary.cert`](../Easy19/Test.lean) |
| C018. Every finitely selectable sequence gives a syntactically easy sequence of codes. | Lean proof without a global choice of selectors. | [`Sequence.general`](../Easy19/Sequence.lean) |
| C019. The filter of $\Omega$ can realize any request preserved by the stated presentation maps. | Lean constructs the countable presentation. The maps can identify names. This is an existence theorem for a new theory. | [`realization`](../Easy19/Assembly.lean), [`exact_omega`](../Easy19/Registry.lean) |
| C020. The Scott sequence is simultaneously filter-easy under both atomic rules. | Lean constructs one EITT per target sequence, proves all equations in every filter environment, and proves $K\ne F$. | [Statement](../Easy19/FilterProblem.lean#L76), [`Simultaneous.combined`](../Easy19/FilterSequence.lean#L69), [proof](../output/pdf/TLCA-19.pdf#page=1) |
| C021. For each closed $G$, one nontrivial filter model identifies every $C(P)$ with $G\,P$ for closed $P$. | Lean proof via the unindexed request. | [`Simultaneous.family`](../Easy19/FilterSequence.lean) |
| C022. The assignment conclusions of C020 follow from ADL Theorems 22 and 27. | Mathematical corollary. Lean checks the deduction for both atomic rules given `ADL22Omega`. The direct C020 proof remains independent. | [`Prior.heads`](../Easy19/Prior.lean#L209), [`Prior.combined`](../Easy19/Prior.lean#L244), [review](../sources/simultaneous.md) |
| C023. Every closed beta fixed point of a filter-easy head is filter-easy and fails even pointwise simple easiness. | Lean proof under each atomic rule. For failure, equality of the head with Scott successor in a single nontrivial EITT suffices. | [`FilterEasy.fixed`](../Easy19/Successor.lean#L79), [`Successor.obstruction`](../Easy19/Successor.lean#L53), [Theorem 4.3](../output/pdf/TLCA-19.pdf#page=9) |
| C024. One theory and request block exact extension for all closed $t=_\beta\Omega\,P\,t$. | Direct Lean proof for both rules. The request is fixed before $P$ and $t$. | [`uniform_failure`](../Easy19/FilterSequence.lean#L28) |
| C025. C020 and a common failed request hold for the same fixed sequence. | Unconditional Lean proof and a second proof assuming `ADL22Omega`. Both use C023's successor argument. Neither uses the finite certificates. | [`Combined`](../Easy19/FilterProblem.lean#L76), [shared consequences](../Easy19/Successor.lean#L90), [signature and dependency tests](../scripts/Contracts.lean) |

The external ADL, graph and product arguments have separate inputs.
Priority for C023 and C025 remains open. The [extension of C020 to all
finitely selectable inputs](../STATE.md#open-question) is open here.
