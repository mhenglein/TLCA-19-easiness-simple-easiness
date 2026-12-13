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

## Read the proof

[Read the complete nine-page PDF](output/pdf/TLCA-19.pdf) or open a section below.

1. [Direct mathematical proof and worked example](paper/proof.md)
2. [Why every requested type can still be added](paper/gain.md)
3. [Carraro and Salibra's argument and the remaining formal inputs](paper/reconstruction.md)
4. [Source notes and search limits](sources/README.md), [claims](research/claims.md)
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
environment. The second command independently checks the printed finite table.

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
| [`Easy19.Comparison.outside_bound`](Easy19/Comparison.lean) | One EITT where $M$ has a type that $I$ lacks. |
| [`Easy19.Reconstruction.conditional`](Easy19/Reconstruction.lean) | The separate product proof **given** model, computability and Visser hypotheses. |

The [clean verification log](results/replay.txt) and [finite calculation](results/table.txt)
record the checks on this version. [STATE.md](STATE.md) separates the two proof routes.


The PDF is prebuilt. Rebuilding it is optional and separate from Lean.
The local script `python3 scripts/paper.py` used Pandoc 3.11 and Tectonic 0.17.0
with its cached TeX bundle and the macOS Georgia, Helvetica Neue and Menlo fonts.
