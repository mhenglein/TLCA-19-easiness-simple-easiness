# Lean proof guide

Start with [the theorem](../Easy19/FilterSequence.lean) and the [shared definitions](../Easy19/FilterProblem.lean).
For a clean replay run `LEAN_NUM_THREADS=2 python3 scripts/check.py` from the root.
The script stages the Lean sources separately, checks the compiler revision and dependency
list, rejects warnings, compares every listed axiom set with the empty list and checks
module coverage. An empty axiom set leaves explicit arguments in place.
See [the receipt](../results/replay.txt).

For an interactive Lean build, run `lake build` and import `Easy19`.
To replay that build, use `lake env leanchecker --verbose Easy19` and
`lake env leanchecker --verbose --fresh Easy19`. The clean script performs both.

| Entry point | What it proves |
|---|---|
| [`Prior.consequence` and `Prior.sequence`](../Easy19/Prior.lean) | Deduction from ADL Theorems 22 and 27. The realization theorem is an explicit argument. |
| [`Simultaneous.SemanticAssignments`](../Easy19/FilterProblem.lean) | The common goal of the direct and conditional proofs. |
| [`Simultaneous.separation`](../Easy19/FilterSequence.lean) | One nontrivial filter theory per target sequence, all assignments, distinctness and the failure of both notions of simple easiness. |
| [`Simultaneous.both`](../Easy19/FilterSequence.lean) | All equations as equalities of denotations under both atomic rules, with a type that distinguishes $K$ from $F$ in the same model. |
| [`Simultaneous.example_targets`](../Easy19/FilterSequence.lean) | A single model for the worked example with infinitely many equations. |
| [`Simultaneous.exact_types`](../Easy19/Simultaneous.lean) | The request uses the targets' types in the final model, under either atomic rule. |
| [`Registry.realization`](../Easy19/Assembly.lean) | One countable presentation that realizes any request preserved by the specified maps. |
| [`Registry.exact_omega`](../Easy19/Registry.lean) | An exact description of the filter of $\Omega$ for these presentations. |
| [`Readout.number_tag`](../Easy19/Readout.lean) | A separate type test for each Scott numeral. |
| [`FilterTheory.eqn_iff_inEnv`](../Easy19/FilterTheory.lean) and [`FilterLaws.action`](../Easy19/FilterLaws.lean) | The equality and application laws for arbitrary filter environments. |
| [`Test.unary_old` and `Test.unary_request`](../Easy19/Invariant.lean) | Every old type and a class of impossible requests. |
| [`Test.five_necessary`](../Easy19/Minimum.lean) | At least five values in the stated certificate format with the specified head equation. |
| [`Sequence.general`](../Easy19/Sequence.lean) | Simultaneous syntactic easiness for finitely selectable inputs. |
| [`Easy19.theory_iff`](../Easy19/Congruence.lean) | Agreement with the intersection of all beta congruences containing the closed equation. |
| [`Easy19.separation`](../Easy19/Separation.lean) | `Easy M ∧ ¬ SimpleEasy M ∧ ¬ SimpleEasyCS M`. |
| [`Easy19.all_readings`](../Easy19/Separation.lean) | Failure for both atomic comparison rules and both ways to quantify over extensions. |
| [`Easy19.semantic_separation`](../Easy19/Filters.lean) | The filter version for that same term. |
| [`Easy19.Fresh.stronger`](../Easy19/Gain.lean) | Easiness, arbitrary type gain and failure of exact filter extension. |
| [`Easy19.Family.separation`](../Easy19/Family.lean) | Consistency, unsolvability, type gain and failure of exactness for every closed input. |
| [`Easy19.Family.beta_iff`](../Easy19/Family.lean) | Preservation and reflection of beta equality. |
| [`Easy19.Family.uniform_outside`](../Easy19/Family.lean) | One type separates every code and $M$ from the identity in one theory. |
| [`Easy19.Sequence.separation`](../Easy19/Sequence.lean) | Arbitrary simultaneous targets for a sequence of distinct counterexamples. |
| [`Easy19.Graph.orthogonal`](../Easy19/Graph.lean) | A symbolic test per Scott numeral that works for all graph webs. |
| [`Easy19.Graph.conditional`](../Easy19/Graph.lean) | The same sequence is graph-easy **given** the graph-model input. |
| [`Easy19.Comparison.outside_bound`](../Easy19/Comparison.lean) | One EITT where $M$ has a type that $I$ lacks. |
| [`Easy19.Reconstruction.conditional`](../Easy19/Reconstruction.lean) | The separate product proof **given** model, computability and Visser hypotheses. |
