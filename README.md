# TLCA 19. An easy sequence with no simple easy member

**[Read the paper (PDF)](output/pdf/TLCA-19.pdf)** · [Theorem statement](Easy19/FilterProblem.lean#L76) · [Direct Lean proof](Easy19/FilterSequence.lean#L69) · [Reproduce](#reproduce)

[LaTeX](paper/TLCA-19.tex) · [BibTeX](paper/TLCA-19.bib) · [Standalone sources](output/TLCA-19-latex.zip) · [Full project ZIP](output/TLCA-19-source.zip)

For **every sequence of closed targets** $N_i$, one countable easy intersection
type theory gives a filter model with $K\ne F$ and $[E_i]=[N_i]$ for **all** $i$.
The model may depend on the sequence. The targets need not be computable.
The [fixed sequence](Easy19/Sequence.lean#L194) consists of pairwise
$\beta$-inequivalent closed unsolvable terms.

**No member is simple easy.** In a separate starting theory, [one request
for exact type gain fails for every index](Easy19/FilterSequence.lean#L28). Both
conclusions hold under either atomic comparison rule.

## The idea

Let $\Delta=\lambda x.x\,x$, $\Omega=\Delta\,\Delta$ and take the Scott
numerals $s_0=\lambda z\,s.z$ and $s_{i+1}=\lambda z\,s.s\,s_i$.
Put $D_i=\lambda x.\Omega\,s_i\,(x\,x)$ and
$E_i=D_i\,D_i$. Then $E_i=_\beta\Omega\,s_i\,E_i$.

- Give $\Omega\,s_i$ the value $\lambda x.N_i$ for every $i$. Unfolding
  gives all the assignments, for example [first projection at zero and
  second everywhere else](Easy19/FilterSequence.lean#L101).
- Give every $\Omega\,s_i$ the value of Scott successor. Granting the
  type for zero forces the type for one, which the old types cannot
  explain. This [fixed-point argument](Easy19/Successor.lean#L79)
  works for any filter-easy head.

[Carraro and Salibra (2012)](https://doi.org/10.1051/ita/2012005) settled
[TLCA 19](https://tlca.di.unito.it/opltlca/opltlcasu26.html). The assignment
clause follows from [Alessi, Dezani-Ciancaglini and Lusin (2004), Theorems 22 and 27](https://users.dimi.uniud.it/~fabio.alessi/folder/Pubblicazioni/adl.pdf#page=14).
The [conditional proof](Easy19/Prior.lean#L244) adds the obstruction.
The direct proof constructs its own models. [Priority for the combination
remains open](sources/simultaneous.md).

## Reproduce

From the project root with Python 3, Lean 4.33.1, Lake and Tectonic 0.17.0, run

```sh
LEAN_NUM_THREADS=1 python3 scripts/check.py
python3 scripts/table.py
python3 scripts/paper.py
```

The [clean build](results/replay.txt) checks all 535 declarations in 30
modules for empty axiom sets, tests [signatures and dependencies](scripts/Contracts.lean),
and replays the proofs from an empty environment. The other commands check
[both printed tables](results/table.txt) and build the PDF and standalone ZIP.
The PDF links to the [audited Lean revision](https://github.com/mhenglein/TLCA-19-easiness-simple-easiness/tree/de54a9080270e36c19c9a38f5095198687e2d2ff/Easy19). The full archive also includes the proofs for offline reading.

For the paper alone, unpack the standalone ZIP and run
`SOURCE_DATE_EPOCH=1797120000 tectonic --untrusted TLCA-19.tex`.

[Lean guide](research/lean.md) · [Claims](research/claims.md) · [Sources](sources/README.md) · [Internal reviews](reviews/README.md) · [Build record](results/publication.md) · [Open question](STATE.md#open-question)
