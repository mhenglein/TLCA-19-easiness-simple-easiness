# TLCA 19. An easy sequence with no simple easy member

**Does easiness imply simple easiness? No.** [Alberto Carraro and Antonino Salibra](https://doi.org/10.1051/ita/2012005)
settled [Problem 19](https://tlca.di.unito.it/opltlca/opltlcasu26.html) in 2012.

**[Read the paper (PDF)](output/pdf/TLCA-19.pdf)** · [Editable LaTeX](paper/TLCA-19.tex) · [BibTeX](paper/TLCA-19.bib) · [Download LaTeX ZIP](https://raw.githubusercontent.com/mhenglein/TLCA-19-easiness-simple-easiness/main/output/TLCA-19-latex.zip)

[Main Lean proof](Easy19/FilterSequence.lean) · [Literature review](sources/simultaneous.md)

We give a fixed infinite sequence of closed terms. For **any sequence of
closed targets**, one nontrivial filter model realizes all the equations
at once. Every member fails simple easiness. The model may depend on
the targets, which need not be computable.

**What follows from prior work?** The assignment part follows from
[Alessi, Dezani-Ciancaglini and Lusin (2004), Theorems 22 and 27](https://users.dimi.uniud.it/~fabio.alessi/folder/Pubblicazioni/adl.pdf#page=14).
[Section 5](output/pdf/TLCA-19.pdf#page=10) gives the deduction. Our contribution
is the explicit family, a uniform proof that its members fail simple
easiness, and a direct constructive Lean verification of the combination.
The [citation review](sources/simultaneous.md#search-record-and-limits)
did not establish priority.

**Formal coverage.** The main Lean proof is unconditional. The
[comparison with the 2004 result](Easy19/Prior.lean), the
[graph-model corollary](Easy19/Graph.lean) and the
[reconstruction of the 2012 proof](Easy19/Reconstruction.lean)
each name their external inputs. The working paper has had internal review only.

## Example

Take the Scott numerals $s_0=\lambda z\,s.z$ and $s_{i+1}=\lambda z\,s.s\,s_i$.
Define

$$
\Delta=\lambda x.x\,x,\quad \Omega=\Delta\,\Delta,\quad
D_P=\lambda x.\Omega\,P\,(x\,x),\quad E_i=D_{s_i}\,D_{s_i}.
$$

One model sends $E_0$ to the first projection $K$ and every later $E_i$
to the second projection $F$, with $K\ne F$. The numeral selects the
output in the unfolding $E_i=_\beta\Omega\,s_i\,E_i$. A different,
one-atom theory forces an extra type that simple easiness forbids.

## Reproduce

Run these commands at the repository root with Python 3, Lean 4.33.1
and Lake. The last command uses Tectonic 0.17.0.

```sh
LEAN_NUM_THREADS=2 python3 scripts/check.py
python3 scripts/table.py
python3 scripts/paper.py
```

The [replay](results/replay.txt) checks 504 declarations with empty axiom
sets in 29 modules and replays the kernel from an empty environment.
[Both finite calculations](results/table.txt) check the actual LaTeX tables.
The last command checks the Lean receipt and declaration links, then builds
the PDF and [standalone ZIP](output/TLCA-19-latex.zip) from the two source
files in a clean directory.

To build only the paper, unpack the LaTeX ZIP and run the following command
in that directory. Tectonic fetches any missing packages on its first run.

```sh
SOURCE_DATE_EPOCH=1797120000 tectonic --untrusted TLCA-19.tex
```

See the [publication record](results/publication.md) for build and review evidence.

[Lean guide](research/lean.md) · [Claims and limits](research/claims.md) · [Sources](sources/README.md) · [Reviews](reviews/README.md) · [Research state](STATE.md) · [Full project ZIP](output/TLCA-19-source.zip)
