# Working agreements for TLCA 19

Keep work, temporary files and build outputs in this repository. Use bounded
local builds on a shared machine. Inspect status, branches, pull requests,
untracked files, and active work before editing. Preserve others' work.
Coordinate manuscript edits through one writer per file. Protect the public
paths and keep the repository's existing review and verification requirements.
Report results in the owning thread and this repository only. Apply the same
scope to delegated reviews.

## Permanent manuscript standard

Apply these rules to every paper, technical companion, appendix and future
edition. The authoritative source is editable LaTeX, including its bibliography
and every required figure or local style. Use the journal conventions in
[the main manuscript](paper/TLCA-19.tex). Never regenerate it from Markdown
or maintain a competing paper in a second format.

- Use the standard single-column 11pt A4 article class, roughly 3 cm margins,
  Latin Modern or Computer Modern text and matching mathematics, black on
  white, justified paragraphs, natural indentation, numbered sections and
  simple page numbers. Use unobtrusive hyperlinks. Let the text and floats
  paginate naturally. Avoid manual page design, decorative elements and
  repeated notices.
- Use a conventional title, recorded authorship, date and abstract. Preserve
  disclosures, give credit precisely and never infer an author or affiliation
  from account ownership. State the problem, result, scope and central idea
  early. Write self-contained mathematical arguments. Include examples,
  related work, limitations and open questions as appropriate. Put long
  supporting proofs and formal details in appendices when that improves flow.
- Use semantic theorem, definition, example, remark and proof environments.
  Use standard mathematical notation, aligned derivations, booktabs tables,
  automatic numbering, labels, cross-references, citations and BibTeX or an
  equivalent bibliography. Prefer standard AMS packages, mathtools, microtype,
  hyperref and cleveref. Use macros only for repeated mathematical structure
  or links. Avoid textual approximations to mathematics.
- Preserve all hypotheses, quantifiers, counterexamples, dependencies,
  citations and qualifications. Distinguish prior results, proved extensions,
  conjectures and open questions. Do not assert priority from a negative
  search. Keep the contribution of the 2004 realization theorem explicit.
  Distinguish unconditional Lean results, conditional reductions and paper
  arguments. Keep pinned links to declarations, toolchain versions and
  reproducible commands in the verification section.

## Verification and publication

1. Compare with the previous edition, the original question, primary sources,
   [claims](research/claims.md) and formal statements. Seek independent
   mathematical and Lean review. Have an independent reader check clarity
   and fidelity after editing. Resolve findings and retain review evidence.
2. Keep Lean pinned. No admissions, hidden hypotheses or circular arguments.
   Run the [documented checks](README.md#reproduce), including exact axiom
   sets, full kernel replay, both printed tables and clean manuscript builds.
   Preserve the receipts and check all conditional inputs separately.
3. Inspect every rendered page. Resolve missing glyphs, overflow, significant
   warnings, broken links and undefined citations or references. Check page
   transitions, equations and bibliography. Update page references and paths.
   Rebuild the standalone source package and confirm it reproduces the PDF.
4. For authorized publication, put the editable source, bibliography,
   standalone source archive, project archive, checks and matching PDF
   together on public main. Keep output/pdf/TLCA-19.pdf stable. Link the PDF
   first in the README and link the source, archive, proofs and short build
   instructions directly. Verify the public default branch, file contents,
   links and checks after publishing. Record the proof revision and outcome.
   Retire redundant formats only after preserving unique content and links.
5. Publishing here does not authorize journal or preprint submission, contact
   with researchers, changes in authorship or changes to other projects.

## Branch hygiene

Branch from current `origin/main` rather than stacking new branches on top of another unmerged worker branch. Keep branches short and flat: integrate small verified increments onto `main` frequently, or keep pushing consecutive steps of a speculative route to the same branch. If more than 5 unmerged worker branches accumulate, integrate and retire ready branches before opening new ones.

After integration into `main`, verify that the worker branch's HEAD is merged
(or its commits are fully incorporated), then delete the remote branch
immediately (`git push origin --delete <branch>`, or let GitHub delete it on PR
merge). When a stacked chain of branches is integrated or superseded by a newer
tip, retire the intermediate branches too so remote branch counts stay small.
Never delete a branch with unmerged commits or an active, unreleased owner
claim unless its contents have been explicitly archived or superseded.
