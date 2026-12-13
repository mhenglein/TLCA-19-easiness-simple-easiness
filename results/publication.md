# Publication record

## Journal manuscript, 13 December 2026

The [working paper](../output/pdf/TLCA-19.pdf) and its four appendices form
one article. The [LaTeX](../paper/TLCA-19.tex) and [BibTeX](../paper/TLCA-19.bib)
are the only inputs to the [standalone package](../output/TLCA-19-latex.zip).
The [full archive](../output/TLCA-19-source.zip) contains every tracked file
except itself. See the [build instructions](../README.md#reproduce) and
[permanent standards](../AGENTS.md).

- We compared the article to the preceding edition and preserved its
  examples, negative results, source links and qualifications. The
  [review notes](../reviews/README.md#review-of-the-journal-manuscript)
  record the independent internal readings. This is a working paper
  without external peer review.
- The [Lean sources](https://github.com/mhenglein/TLCA-19-easiness-simple-easiness/tree/6b8cc756e1b02a6f5d2fdcdeb18749c5c508145d/Easy19)
  are unchanged. A clean Lean 4.33.1 build reproduced the [audit](replay.txt)
  with 504 empty axiom lists, all 29 modules replayed and a fresh kernel
  replay of the root and imports. Both [printed tables](table.txt) match
  their Lean rows and the independent finite calculations.
- Tectonic 0.17.0 built the paper in a clean directory. Rebuilding from
  the two-file ZIP and from the full archive on the same machine produced
  identical PDFs. We inspected every rendered page. No missing glyph,
  overflow, unresolved reference or citation remained. The PDF embeds all
  fonts and retains all 15 distinct external destinations of the prior
  edition. We checked the 53 Lean links against the pinned declarations.
- The central theorem is unconditional. Section 5 explains the consequence
  of the 2004 result. Appendix D states what remains external for that route,
  graph models and the Carraro–Salibra reconstruction. The
  [literature review](../sources/simultaneous.md) does not establish priority
  for the combination.

| File | SHA-256 |
|---|---|
| TLCA-19.tex | `d6c90f37412e0affcb086b66d2fe68c287c824c58716852948db8dccbf0a87de` |
| TLCA-19.bib | `dc61488998a1f394416ee412386c00ee07c15dfe1743956dd189a564e2563018` |
| TLCA-19.pdf | `4876d327d10da8d18f26e36674bbbefd5de68681f052290239e821e9fbe166aa` |
| TLCA-19-latex.zip | `8dba48d5ea95fa518c88fdc74019d2c5681a4ccbadab0a228fa2bb7a5a7e2bf0` |

### Public verification

The [manuscript commit](https://github.com/mhenglein/TLCA-19-easiness-simple-easiness/commit/5c6a387ed9b10a7196d8dc4cb2b9896f00e132d7)
was published on public `main`. We matched all 60 GitHub files to the
commit, checked 181 internal repository links and verified the page
headings targeted by the PDF links. All 146 internal PDF links resolved.
We downloaded the standalone ZIP from GitHub and used the README command
to rebuild the public PDF byte for byte.

Only `main` remained. There were no open issues or pull requests and no
branch cleanup to perform. GitHub reported no workflow runs or check runs
for this commit. Verification ran locally. The subsequent record update
changes only this file and its copy in the full archive.

## Previous [19-page edition](https://github.com/mhenglein/TLCA-19-easiness-simple-easiness/commit/2efa906cff7f8a53cb0e14cd55bdf288d71b1ff6)

13 December 2026. The [proof and paper revision](https://github.com/mhenglein/TLCA-19-easiness-simple-easiness/commit/6b8cc756e1b02a6f5d2fdcdeb18749c5c508145d)
contains the literature deduction, shared Lean statements, direct proof,
LaTeX source, PDF and verification logs. The following packaging commit
adds this record and refreshes the [portable archive](https://github.com/mhenglein/TLCA-19-easiness-simple-easiness/blob/2efa906cff7f8a53cb0e14cd55bdf288d71b1ff6/output/TLCA-19-source.zip).

- [Clean replay](https://github.com/mhenglein/TLCA-19-easiness-simple-easiness/blob/2efa906cff7f8a53cb0e14cd55bdf288d71b1ff6/results/replay.txt) with Lean 4.33.1. All 504 source declarations
  in 29 modules have empty axiom sets. The ADL comparison keeps its
  [named external premise](https://github.com/mhenglein/TLCA-19-easiness-simple-easiness/blob/2efa906cff7f8a53cb0e14cd55bdf288d71b1ff6/Easy19/Prior.lean).
- [Both tables](https://github.com/mhenglein/TLCA-19-easiness-simple-easiness/blob/2efa906cff7f8a53cb0e14cd55bdf288d71b1ff6/results/table.txt) agree with the Lean rows. The standalone
  [LaTeX](https://github.com/mhenglein/TLCA-19-easiness-simple-easiness/blob/2efa906cff7f8a53cb0e14cd55bdf288d71b1ff6/paper/TLCA-19.tex) produced the same [19-page PDF](https://github.com/mhenglein/TLCA-19-easiness-simple-easiness/blob/2efa906cff7f8a53cb0e14cd55bdf288d71b1ff6/output/pdf/TLCA-19.pdf)
  twice on macOS with Tectonic 0.17.0. See [build steps](https://github.com/mhenglein/TLCA-19-easiness-simple-easiness/blob/2efa906cff7f8a53cb0e14cd55bdf288d71b1ff6/README.md#reproduce).
- The old Markdown section URLs lead to the relevant pages. The source
  archive includes all tracked files except itself, with no downloaded
  papers or build directories.
- Both public branches started at `ca2a1d6`. The research branch contained
  no separate work to rescue. The integrated default branch supersedes it.
  The review found no open pull requests or issues to close.
- The [literature review](https://github.com/mhenglein/TLCA-19-easiness-simple-easiness/blob/2efa906cff7f8a53cb0e14cd55bdf288d71b1ff6/sources/simultaneous.md) distinguishes an
  implication of published results from priority for the combination.
  The full ADL, graph-model and product constructions remain external
  to their respective conditional proofs. They are unnecessary for the
  main theorem.

| Artifact | SHA-256 |
|---|---|
| LaTeX | `415705acc31779f8bded518c1010b7fd3edcf5a53e6bf4d3f7b3ceba3c05157c` |
| PDF | `f4e9c9a20445616aebd8fc2c8c0ceeb76a7609f31c0fd7a337600fbe5632f335` |
