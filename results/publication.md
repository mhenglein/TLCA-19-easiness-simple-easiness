# Publication record

13 December 2026. The [proof and paper revision](https://github.com/mhenglein/TLCA-19-easiness-simple-easiness/commit/6b8cc756e1b02a6f5d2fdcdeb18749c5c508145d)
contains the literature deduction, shared Lean statements, direct proof,
LaTeX source, PDF and verification logs. The following packaging commit
adds this record and refreshes the [portable archive](../output/TLCA-19-source.zip).

- [Clean replay](replay.txt) with Lean 4.33.1. All 504 source declarations
  in 29 modules have empty axiom sets. The ADL comparison keeps its
  [named external premise](../Easy19/Prior.lean).
- [Both tables](table.txt) agree with the Lean rows. The standalone
  [LaTeX](../paper/TLCA-19.tex) produced the same [19-page PDF](../output/pdf/TLCA-19.pdf)
  twice on macOS with Tectonic 0.17.0. See [build steps](../README.md#reproduce).
- The old Markdown section URLs lead to the relevant pages. The source
  archive includes all tracked files except itself, with no downloaded
  papers or build directories.
- Both public branches started at `ca2a1d6`. The research branch contained
  no separate work to rescue. The integrated default branch supersedes it.
  The review found no open pull requests or issues to close.
- The [literature review](../sources/simultaneous.md) distinguishes an
  implication of published results from priority for the combination.
  The full ADL, graph-model and product constructions remain external
  to their respective conditional proofs. They are unnecessary for the
  main theorem.

| Artifact | SHA-256 |
|---|---|
| LaTeX | `415705acc31779f8bded518c1010b7fd3edcf5a53e6bf4d3f7b3ceba3c05157c` |
| PDF | `f4e9c9a20445616aebd8fc2c8c0ceeb76a7609f31c0fd7a337600fbe5632f335` |
