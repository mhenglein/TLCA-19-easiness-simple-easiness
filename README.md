# TLCA 19. Simultaneous filter easiness

Does easiness imply simple easiness? **No.**

**One infinite sequence can take any prescribed closed values in a single
nontrivial filter model. Every member fails simple easiness.**

[Read the working paper](output/pdf/TLCA-19.pdf) · [Edit the LaTeX](paper/TLCA-19.tex) · [Main Lean theorem](Easy19/FilterSequence.lean) · [Verification log](results/replay.txt) · [Source archive](output/TLCA-19-source.zip)

Define the following closed terms with applications grouped to the left.

$$
\begin{aligned}
 \Delta &= \lambda x.x\,x, & \Omega &= \Delta\,\Delta,\\
 s_0 &= \lambda z\,s.z, & s_{i+1} &= \lambda z\,s.s\,s_i,\\
 D_P &= \lambda x.\Omega\,P\,(x\,x), & E_i &= D_{s_i}\,D_{s_i}.
\end{aligned}
$$

For every sequence of closed targets $N_i$ we construct one countable easy
intersection type theory in which the filter interpretations of $E_i$ and
$N_i$ agree for every index and every environment. The model can depend on
the targets, which need not be computable. For example, it can send $E_0$
to the first projection $K$ and every later term to the second projection $F$,
keeping $K$ and $F$ distinct.

Each $E_i$ unfolds to $\Omega\,s_i\,E_i$. A type test on $s_i$ selects the
requested output. A different, one-atom theory witnesses the failure of simple
easiness. Granting a certain type there forces an extra type that exactness
forbids. The same terms are unsolvable and pairwise beta-inequivalent.

[Alberto Carraro and Antonino Salibra](https://doi.org/10.1051/ita/2012005)
settled [TLCA Problem 19](https://tlca.di.unito.it/opltlca/opltlcasu26.html) in
2012. The direct proof here combines an explicit sequence, simultaneous
filter easiness and failure of simple easiness at every position. Lean
verifies that combination without an external model-existence hypothesis.
We do not claim priority. See the [source notes](sources/README.md).

## Read the proofs

1. [Simultaneous filter easiness](paper/sequence.md) constructs the model and proves exact equality at every position.
2. [The shared obstruction](paper/family.md) proves the old-type invariant and the five-value minimum for this certificate. It also treats finite selection and graph models.
3. [Definitions and the smaller term](paper/proof.md) give the separate witness $Y\Omega$ and the elementary consistency proof.
4. [Conservative extension](paper/gain.md) explains why adding a requested type alone succeeds.
5. [Carraro and Salibra's proof](paper/reconstruction.md) reconstructs the published argument and identifies its external inputs.

The general syntactic sequence argument adapts
[Manzonetto and Salibra, Lemma 5](https://www.irif.fr/~gmanzone/papers/mfcs08.pdf).
The separate graph-model corollary uses
[Berline and Salibra, Theorem 37](https://doi.org/10.1016/j.tcs.2005.11.005).
Its model-existence step and the published product construction remain
conditional in Lean. The [claim list](research/claims.md) and [internal reviews](reviews/README.md)
give the precise boundaries.

## Verify locally

From this directory, with Lean 4.33.1, Lake and Python 3 on the path, run

```sh
python3 scripts/check.py
python3 scripts/table.py
```

The first command copies just the Lean inputs to a fresh local build directory,
checks the pinned compiler revision and empty dependency list, and builds without
warnings. It compares the complete output of `#print axioms` with the expected
empty lists for the source declarations. It then checks the module inventory
against Lean's kernel replay, and replays the root and imports from an empty
environment. The second command independently checks both printed tables.

For an interactive Lean build, run `lake build` and import `Easy19`.
To replay that build, use `lake env leanchecker --verbose Easy19` and
`lake env leanchecker --verbose --fresh Easy19`. The clean script performs both.

| Entry point | What it proves |
|---|---|
| [`Simultaneous.separation`](Easy19/FilterSequence.lean) | One nontrivial filter theory per target sequence, all assignments, distinctness and the failure of both notions of simple easiness. |
| [`Simultaneous.both`](Easy19/FilterSequence.lean) | All equations as equalities of denotations under both atomic rules, with a type that distinguishes $K$ from $F$ in the same model. |
| [`Simultaneous.example_targets`](Easy19/FilterSequence.lean) | A single model for the worked example with infinitely many equations. |
| [`Simultaneous.exact_types`](Easy19/Simultaneous.lean) | The request uses the targets' types in the final model, under either atomic rule. |
| [`Registry.realization`](Easy19/Assembly.lean) | One countable presentation that realizes any request preserved by the specified maps. |
| [`Registry.exact_omega`](Easy19/Registry.lean) | An exact description of the filter of $\Omega$ for these presentations. |
| [`Readout.number_tag`](Easy19/Readout.lean) | A separate type test for each Scott numeral. |
| [`FilterTheory.eqn_iff_inEnv`](Easy19/FilterTheory.lean) and [`FilterLaws.action`](Easy19/FilterLaws.lean) | The equality and application laws for arbitrary filter environments. |
| [`Test.unary_old` and `Test.unary_request`](Easy19/Invariant.lean) | Every old type and a class of impossible requests. |
| [`Test.five_necessary`](Easy19/Minimum.lean) | At least five values in the stated certificate format with the specified head equation. |
| [`Sequence.general`](Easy19/Sequence.lean) | Simultaneous syntactic easiness for finitely selectable inputs. |
| [`Easy19.theory_iff`](Easy19/Congruence.lean) | Agreement with the intersection of all beta congruences containing the closed equation. |
| [`Easy19.separation`](Easy19/Separation.lean) | `Easy M ∧ ¬ SimpleEasy M ∧ ¬ SimpleEasyCS M`. |
| [`Easy19.all_readings`](Easy19/Separation.lean) | Failure for both atomic comparison rules and both ways to quantify over extensions. |
| [`Easy19.semantic_separation`](Easy19/Filters.lean) | The filter version for that same term. |
| [`Easy19.Fresh.stronger`](Easy19/Gain.lean) | Easiness, arbitrary type gain and failure of exact filter extension. |
| [`Easy19.Family.separation`](Easy19/Family.lean) | Consistency, unsolvability, type gain and failure of exactness for every closed input. |
| [`Easy19.Family.beta_iff`](Easy19/Family.lean) | Preservation and reflection of beta equality. |
| [`Easy19.Family.uniform_outside`](Easy19/Family.lean) | One type separates every code and $M$ from the identity in one theory. |
| [`Easy19.Sequence.separation`](Easy19/Sequence.lean) | Arbitrary simultaneous targets for a sequence of distinct counterexamples. |
| [`Easy19.Graph.orthogonal`](Easy19/Graph.lean) | A symbolic test per Scott numeral that works for all graph webs. |
| [`Easy19.Graph.conditional`](Easy19/Graph.lean) | The same sequence is graph-easy **given** the graph-model input. |
| [`Easy19.Comparison.outside_bound`](Easy19/Comparison.lean) | One EITT where $M$ has a type that $I$ lacks. |
| [`Easy19.Reconstruction.conditional`](Easy19/Reconstruction.lean) | The separate product proof **given** model, computability and Visser hypotheses. |

The [clean verification log](results/replay.txt) and [finite calculation](results/table.txt)
record the checks on this version. [STATE.md](STATE.md) separates the proof routes.

## Build the paper

The editable [LaTeX](paper/TLCA-19.tex) is self-contained, including references and tables.
Run the following from the repository root with Tectonic 0.17.0.

```sh
mkdir -p output/pdf
SOURCE_DATE_EPOCH=1797120000 tectonic --untrusted --outdir output/pdf paper/TLCA-19.tex
```

The [PDF](output/pdf/TLCA-19.pdf) uses Georgia, Helvetica Neue and Menlo on macOS.
The source specifies the Helvetica Neue faces by PostScript name.
Latin Modern is the fallback. Other fonts can change line and page breaks.
To regenerate both files from the Markdown sections and the verification log,
run `python3 scripts/paper.py` with Pandoc 3.11 and a cached Tectonic bundle.
It checks that the replay receipt matches the Lean inputs.
This command replaces edits to the LaTeX file.
