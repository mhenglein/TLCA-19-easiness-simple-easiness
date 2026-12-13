# TLCA 19. Easiness versus simple easiness

**No.** The same closed term is easy and fails simple easiness.

```text
Δ = λx. x x
Ω = Δ Δ
D = λx. Ω (x x)
M = D D
```

For example, to equate $M$ with the identity $I$, set $\Omega=\lambda u.I$.
Then $M=\Omega\,M=I$. Lean checks consistency for every closed target.

You can give $M$ any requested type in some
conservative extension. For one starting theory, asking for $a$ forces the extra
type $\top\to a$. Its old types together with $a$ cannot explain the extra type.
That violates the exactness clause of simple easiness.

[Carraro and Salibra](https://doi.org/10.1051/ita/2012005) solved
[the original problem](https://tlca.di.unito.it/opltlca/opltlcasu26.html).
This project gives a direct explicit proof and a separate reconstruction of
their proof. The direct proof does not require the product of models, a
computability theorem or any unproved Lean premise. Priority for the explicit
construction is unverified.

## A stronger result

The [family proof](paper/family.md) uses a five-value table. Write $C(P)=Y(\Omega\,P)$
for the explicit fixed point in that note. Every closed input gives an easy term
that fails simple easiness. One conservative extension can give every member the
same requested type.

- **The encoding preserves the full equality problem.** $C(P)=_\beta C(Q)$ if and only
  if $P=_\beta Q$ for closed inputs.
- **A sequence admits independent assignments.** Take the Scott numerals $s_i$.
  For any sequence of closed targets $N_i$, a single consistent theory satisfies
  $C(s_i)=N_i$ for every $i$. These witnesses are pairwise beta-inequivalent.

The sequence argument adapts [Manzonetto and Salibra, Lemma 5](https://www.irif.fr/~gmanzone/papers/mfcs08.pdf).
The [graph-model refinement](paper/family.md#4-a-graph-model-corollary-for-the-same-numerals)
uses [Berline and Salibra](https://doi.org/10.1016/j.tcs.2005.11.005).
Lean proves the syntactic sequence theorem unconditionally. The graph-model existence
step remains external.

## Read the proof

[Read the working paper](output/pdf/TLCA-19.pdf) or [edit the LaTeX source](paper/TLCA-19.tex).

1. [Direct mathematical proof and worked example](paper/proof.md)
2. [The explicit family and independent choices](paper/family.md)
3. [Why every requested type can still be added](paper/gain.md)
4. [Carraro and Salibra's argument and the remaining formal inputs](paper/reconstruction.md)
5. [Source notes and search limits](sources/README.md), [claims](research/claims.md)
   and [independent internal reviews](reviews/README.md)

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
record the checks on this version. [STATE.md](STATE.md) separates the two proof routes.

## Build the paper

The editable [LaTeX](paper/TLCA-19.tex) is self-contained, including references and tables.
Run the following from the repository root with Tectonic 0.17.0.

```sh
mkdir -p output/pdf
tectonic --untrusted --outdir output/pdf paper/TLCA-19.tex
```

The [PDF](output/pdf/TLCA-19.pdf) uses Georgia, Helvetica Neue and Menlo on macOS.
Latin Modern is the fallback. Other fonts can change line and page breaks.
To regenerate both files from the Markdown sections and the verification log,
run `python3 scripts/paper.py` with Pandoc 3.11 and a cached Tectonic bundle.
This command replaces edits to the LaTeX file.
