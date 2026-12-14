# Publication record

## Portable declaration links, 14 December 2026

The [reading copy](../output/pdf/TLCA-19.pdf) now links directly to the
[audited proof tree](https://github.com/mhenglein/TLCA-19-easiness-simple-easiness/tree/de54a9080270e36c19c9a38f5095198687e2d2ff/Easy19).
The 62 declaration links work without unpacking the project.
The [LaTeX ZIP](../output/TLCA-19-latex.zip) contains the two files needed
to typeset it. The [project ZIP](../output/TLCA-19-source.zip) includes
the proofs for offline reading and all other tracked files except itself.

The [reproduction commands](../README.md#reproduce) preserve the
[535-declaration replay](replay.txt) and [table results](table.txt).
The earlier local edition below records the previous PDF and its checksums.

| File | SHA-256 |
|---|---|
| TLCA-19.tex | `309eb8a4f7e09a2f8a4f63d3365920685bbb0123e0e9d2f2ec01ac19602061d5` |
| TLCA-19.bib | `c3d81b8c5e08fe2d1d2c710372841f4f7a7bbbdee8607d6bb485419531bba02f` |
| TLCA-19.pdf | `29be46009aca69de50328d74568035ad8f9bd607b16ee3463b90bc3e2486171a` |
| TLCA-19-latex.zip | `40c65481e95366b85b4350fe7f6dda7e2b7601f0b0e33a0e6c24f9d5f5b3408f` |

## Local working revision, 14 December 2026

The [22-page paper](../output/pdf/TLCA-19.pdf), [LaTeX](../paper/TLCA-19.tex),
[BibTeX](../paper/TLCA-19.bib), [standalone source](../output/TLCA-19-latex.zip)
and [full project](../output/TLCA-19-source.zip) belong together.
The revision is local on `codex/tlca-19-20261214`. The public baseline is the
[13 December tree](https://github.com/mhenglein/TLCA-19-easiness-simple-easiness/tree/cf05c3aed0a7a3e8e7e36da0bf795989a3ab44b3).
See [issue #1](https://github.com/mhenglein/TLCA-19-easiness-simple-easiness/issues/1)
and the [reproduction commands](../README.md#reproduce).

- The audited proof commit is `de54a9080270e36c19c9a38f5095198687e2d2ff`.
  [The clean receipt](replay.txt) records the Lean 4.33.1 revision and the
  source and client digests. All 535 declarations in 30 modules had empty
  axiom lists. All 504 declaration names from the baseline remain.
  Replaying every module from imports and the root with
  `leanchecker --fresh` succeeded.
- The [client](../scripts/Contracts.lean) checks the order of the witnesses
  and the types of the direct and conditional results. Its project dependency
  check finds the Scott observations and successor obstruction on both routes.
  The direct theorem uses `Registry.realization`. The ADL comparison assumes
  `ADL22Omega` and uses `Prior.continuous`. Neither proof uses the finite
  tables, graph input or product reconstruction. See the
  [independent internal reviews](../reviews/README.md#review-of-the-successor-proof-14-december-2026)
  for the mathematical checks and negative controls.
- [Finite checks](table.txt) matched all six and five LaTeX rows to Lean,
  including closure under meets and arrows with 14 and 9 interpretations
  respectively. These calculations supplement the kernel proofs.
- Tectonic 0.17.0 built the paper in a clean directory with no missing
  characters, overflow, unresolved references or citations. All 22 pages
  were inspected. All 18 fonts are embedded and all 162 internal PDF links
  resolve. All 19 distinct external destinations other than Lean links from
  the preceding edition remain, with four added source links.
- All 62 distinct Lean links match the source declarations. As this proof
  revision is local, the PDF uses paths relative to `output/pdf/` in the full
  project. A detached PDF or a viewer blocking local links needs the
  [Lean guide](../research/lean.md). The manuscript records the proof commit.
- Unpacking the two-file LaTeX archive and running the standalone command
  reproduced the PDF byte for byte. The full ZIP contains the other 61
  tracked paths, including the two-file ZIP and the tests, with no caches
  or third-party papers. A clean extraction reproduced the Lean receipt,
  table receipt, PDF and standalone ZIP byte for byte on the same machine.
  We checked 231 local Markdown links including the Lean line numbers,
  section anchors and PDF page references.

The [claim ledger](../research/claims.md) and [source review](../sources/simultaneous.md)
distinguish the 2004 model theorem from the extra proof about exact extensions.
Historical priority and the [finite selection question](../STATE.md#open-question)
remain open. The working paper has had internal review only.

| File | SHA-256 |
|---|---|
| TLCA-19.tex | `f871f7058c9b7b953f76044a55e5a3d35a1efe47d98d331c4a6a72db82073af1` |
| TLCA-19.bib | `c3d81b8c5e08fe2d1d2c710372841f4f7a7bbbdee8607d6bb485419531bba02f` |
| TLCA-19.pdf | `c9933cdd91d44f23bd9d52a8e3616a734c8e27ec16c7224fc8fafb1ab06042fb` |
| TLCA-19-latex.zip | `34d668ab6a5c47989ec33d022a33f2bf8f8e4a00c6a4807e3185c3c64d50660a` |

## Journal manuscript, 13 December 2026

The [working paper](https://github.com/mhenglein/TLCA-19-easiness-simple-easiness/blob/cf05c3aed0a7a3e8e7e36da0bf795989a3ab44b3/output/pdf/TLCA-19.pdf) and its four appendices form
one article. The [LaTeX](https://github.com/mhenglein/TLCA-19-easiness-simple-easiness/blob/cf05c3aed0a7a3e8e7e36da0bf795989a3ab44b3/paper/TLCA-19.tex) and [BibTeX](https://github.com/mhenglein/TLCA-19-easiness-simple-easiness/blob/cf05c3aed0a7a3e8e7e36da0bf795989a3ab44b3/paper/TLCA-19.bib)
are the only inputs to the [standalone package](https://github.com/mhenglein/TLCA-19-easiness-simple-easiness/blob/cf05c3aed0a7a3e8e7e36da0bf795989a3ab44b3/output/TLCA-19-latex.zip).
The [full archive](https://github.com/mhenglein/TLCA-19-easiness-simple-easiness/blob/cf05c3aed0a7a3e8e7e36da0bf795989a3ab44b3/output/TLCA-19-source.zip) contains every tracked file
except itself. See the [build instructions](https://github.com/mhenglein/TLCA-19-easiness-simple-easiness/blob/cf05c3aed0a7a3e8e7e36da0bf795989a3ab44b3/README.md#reproduce) and
[permanent standards](https://github.com/mhenglein/TLCA-19-easiness-simple-easiness/blob/cf05c3aed0a7a3e8e7e36da0bf795989a3ab44b3/AGENTS.md).

- We compared the article to the preceding edition and preserved its
  examples, negative results, source links and qualifications. The
  [review notes](https://github.com/mhenglein/TLCA-19-easiness-simple-easiness/blob/cf05c3aed0a7a3e8e7e36da0bf795989a3ab44b3/reviews/README.md#review-of-the-journal-manuscript)
  record the independent internal readings. This is a working paper
  without external peer review.
- The [Lean sources](https://github.com/mhenglein/TLCA-19-easiness-simple-easiness/tree/6b8cc756e1b02a6f5d2fdcdeb18749c5c508145d/Easy19)
  are unchanged. A clean Lean 4.33.1 build reproduced the [audit](https://github.com/mhenglein/TLCA-19-easiness-simple-easiness/blob/cf05c3aed0a7a3e8e7e36da0bf795989a3ab44b3/results/replay.txt)
  with 504 empty axiom lists, all 29 modules replayed and a fresh kernel
  replay of the root and imports. Both [printed tables](https://github.com/mhenglein/TLCA-19-easiness-simple-easiness/blob/cf05c3aed0a7a3e8e7e36da0bf795989a3ab44b3/results/table.txt) match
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
  [literature review](https://github.com/mhenglein/TLCA-19-easiness-simple-easiness/blob/cf05c3aed0a7a3e8e7e36da0bf795989a3ab44b3/sources/simultaneous.md) does not establish priority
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
