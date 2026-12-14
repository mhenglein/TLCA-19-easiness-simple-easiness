# Independent internal checks

13 December 2026. Two agents carried out read-only reviews of the original separation.
These are internal reviews. No author, referee or other external reviewer was contacted.
The reviewers inspected the mathematics and code. The main session ran the compiled
checks recorded [here](../results/replay.txt).

## Mathematical review of the original result

- The reviewer independently worked through the exactness obstruction, the derivation
  of $M:b$ from $M:a$, the six-value table and the invariant for every old type.
  They confirmed the one-atom presentation. The symbol $b$ must denote $\top\to a$
  in this construction.
- They required a restricted soundness proof for the two needed abstraction rows.
  [Test.lean](../Easy19/Test.lean) supplies it through `Eval`, `sound_has` and the generalized `eval_fix`.
  Nobody assumes a finite model of all lambda terms.
- In a second pass they checked the original comparison theory, the polarity and index choices in
  the fresh extension, and the proof that saturating the edge list preserves order.
  They distinguished the universal EITT bound from the separate product-transfer input.
- They reviewed all three mathematical notes, including the calculation with $K,I$
  and the eta expansion on p. 312. The final text limits the constant-domain condition
  to branches in atom equations, spells out preservation of head shape, and names the
  external product transfer. We do not classify $M$ as mute or root-active. Its
  unfolded form has a looping term on the left of an application.

## Lean review of the original result

- The first pass inspected substitution, diamond, the overlap at $\Omega$, consistency,
  application generation, the finite proof, conservativity and exactness.
  It identified a need to separate the two readings of the atom clause and require
  nonempty branch lists in both. Both changes were made. The literal extra-axiom reading
  is supported by [ADL Definition 2(5)](../sources/README.md#two-readings-of-the-atomic-rule).
- The follow-up checked the affected definitions, filter interpretation, fresh
  approximations, order reflection, validity after saturation and `Fresh.stronger`.
  It found no circularity. Scheme failure is checked separately by `no_scheme`.
- The final pass checked [Reconstruction.lean](../Easy19/Reconstruction.lean),
  the verification script, replay log and conditional proof boundary.
  The source-index link noted during review now resolves.
- The audits check the declarations as formalized. The correspondence between the
  formalization and the intended mathematical definitions remains a human-review question.
  The kernel replay uses Lean's own kernel, not an independently implemented kernel.

## Extension to a sequence

The mathematics reviewer independently checked the following points.

- In the five-value table, the interpretations of $a$, $b$ and $a\to b$ are
  $\{d,z\}$, $\{o,z\}$ and $\{d,z\}$. The two abstraction rows and the extreme
  values give the required bounds. The arbitrary argument inherits the bound
  $z$ because every type contains it. This does not assign a value to every
  lambda term in a finite model.
- The derivation of $\Omega\,P:a\to b$ uses only the old atom equation and
  universal typing of $P$. The fixed-point rule then gives the forced extra type.
- The finite lookups select the requested targets. Eventual agreement is stable
  under substitution and binary rules. Any equality of the two projections would
  already hold in a consistent finite stage.
- Each symbolic token for the Scott numerals has only finite argument sets.
  Its flattening is the one used by Berline and Salibra. The singleton application
  case uses injectivity. The transfer needs the same graph model to satisfy all
  equations. Theorem 37 in the HAL manuscript provides that simultaneous result.
  The graph-model input remains explicit in [Graph.lean](../Easy19/Graph.lean).

The Lean reviewer checked the `Eval.any` bound, cancellation of applications
headed by $\Omega$, and the quantifiers in `EasyIn`. One relation has to satisfy
all equations for each given target sequence. The reviewer checked that
`GraphInput` is external and verified the final [sequence statement](../Easy19/Sequence.lean)
after the two named definitions were added explicitly. The primary session
ran the compiler and verifier. These reviews did not independently replay Lean.

## Simultaneous filter construction

Two internal reviewers worked on separate modules as well as reading work by
others. One wrote [Readout.lean](../Easy19/Readout.lean) and the other wrote
[FilterTheory.lean](../Easy19/FilterTheory.lean). These checks are internal
cross-reviews. The compiler, axiom audit, kernel replay and paper build were run
separately by the main session.

- The first reviewer checked the finite-label argument for circularity.
  Each candidate uses its own typings. The global set of labels is defined
  before its presentation is used in the argument adding one entry. Its
  decoding is independent of any choice of representative.
- The review highlighted that the presentation maps may identify names.
  They preserve typing, and the theorem asks only for a suitable model.
  It does not assert that this model conservatively extends an arbitrary
  starting theory. Freshness in the last step concerns the auxiliary copy.
- The same review checked the stronger old-type result, the five-value bound
  with the stated head equation, and the quantifiers in finite selection.
- In the concrete construction the reviewer checked the request, both atomic
  comparison rules, the filter laws and the single model for all positions.
  They suggested exposing the separating type directly. The revised
  [semantic statement](../Easy19/FilterSequence.lean) puts one model and one
  distinguishing type outside the index quantifier. A follow-up reading
  confirmed this and the two explicit convention instances.
- The second reviewer checked the exact filter proof, the countable union of
  labelled presentations, the numeral tests, saturation of atomic comparisons
  and the laws for arbitrary filter environments. They also checked the
  final statement of simultaneous separation and the four new declarations
  spelling out the denotation and the distinguishing type. They reported
  no remaining logical issue. The graph and original product constructions
  keep their separate hypotheses.

## Checks beyond review

The [table checker](../scripts/table.py) compares both printed tables with
the Lean rows. It independently closes the type interpretations under meets
and arrows, checks the abstractions and tests the old-type obstruction on
all 14 sets for the original term and all 9 sets for the family.
See [the finite results](../results/table.txt). Lean proves the result by induction
on types independently of the script.

## Paper and source checks for the 18-page edition

The first independent rebuild used a different bold face from the same
macOS font collection. Naming the Helvetica Neue faces explicitly fixed
that variation. Two clean Tectonic builds then reproduced the earlier
18-page PDF byte for byte on the same machine.

The source archive contains all tracked files except itself. The checks
compared every archived file and verified the hash of the Lean inputs against
the kernel replay receipt. A separate checkout built the public library and
imported the simultaneous theorem, both conventions and the individual witness.

## Review of the literature deduction

The mathematics reviewer independently checked the assignment argument.
The one-arrow type in the ADL predicate works because the requested
value is a constant function. The direct proof uses the original target
and a second arrow with domain top. The reviewer checked the use of all
proper markers, finite supports, and the distinction between a theorem
about the common head and a theorem about each fixed point.

The [comparison](../Easy19/Prior.lean) explicitly assumes the published
realization result. Its mathematical translation remains reviewable.
See [the literature review](../sources/simultaneous.md) for the claim limits.

The Lean reviewer inspected the integrated module and the shared goal
definitions. They confirmed that the comparison applies simple easiness
only to the head, uses a single model for all indices, and transports
both statements across the two atomic rules. The review identified the
need to explain the translation of conservative unions and the source of
the proper type in the external premise. The [translation note](../sources/simultaneous.md#translating-the-paper-input)
now spells these out. The reviewer read the code. The main session ran
the compiler and kernel checks.

## Source comparison for the 19-page edition

The following checks concern [the previous edition](https://github.com/mhenglein/TLCA-19-easiness-simple-easiness/commit/2efa906cff7f8a53cb0e14cd55bdf288d71b1ff6).

All five earlier Markdown sections were independently converted with
Pandoc 3.11 using the former generator's options. Each converted section
was present in full in the LaTeX before the change. The old paths now
link to the paper, source and relevant Lean files. The table test reads
LaTeX directly. The two clean paper builds agreed byte for byte on this
machine. We inspected the 19 rendered pages and the new deduction on page 5.

## Review of the journal manuscript

An independent internal reader read the entire revised paper before opening
Lean, then compared it with the preceding LaTeX and checked selected proofs.
The reader found the mathematical arguments preserved. We addressed five
requests and the reader checked the revised passages.

- The abstract specifies which proofs Lean checks directly.
- For each requested type, one extension suffices for all family members.
- The fixed-point lemma assumes a closed head with a derivable arrow type.
  Its proof explains why that typing is available in every basis.
- The filter test spells out the upward closure argument at the empty
  entry and the mismatched numeral.
- The comparison with Alessi, Dezani-Ciancaglini and Lusin explicitly
  requires the continuity conditions in their Definition 20.

The final check also corrected the summary of finite selection in Section 8.
For an easy head, finite selection of inputs suffices for syntactic
consistency of the assigned equations.

The first four sections give the main proof. Section 5 contains the ADL
deduction. Sections 6 and 7 retain the finite selectors, graph tests,
type gain and separating type. Appendices A–D keep the syntactic proof,
restricted lower bound, conservativity argument, reconstruction of the
2012 proof and formal dependencies. All five earlier section links point
to the corresponding material in this edition.

A separate Lean reader compared the formal statements with the manuscript.
They checked that one model suffices for all indices, that the environment
form is available, and that the ADL, graph and product arguments retain
their explicit hypotheses. We distinguished the following proofs in
Appendix D.

- `Simultaneous.separation` packages the two source readings.
  `Family.separation` gives both quantifier orders under each atomic rule.
- `Registry.justified` and `Registry.full` give the two inclusions for the
  requested entries. `Registry.realization` identifies the generated filter.

The reader questioned the step from $K \le K I$ to $K x \le I$ and
confirmed it after checking the reduction $(K I)x=I$. Appendix C now
shows both applications. It also marks closure under conversion of closed
terms as explicit in our statement. Carraro and Salibra give this property
in the proof of Theorem 8.3.

## Review of the successor proof, 14 December 2026

Three independent internal readers examined the mathematics, Lean and
sources. The writer ran the [checks](../results/replay.txt). The reviews
and the kernel tests address different questions.

- **Mathematics.** A reader derived the Scott successor test and checked the
  two inclusions for the heads. The negative proof needs a fixed point in
  beta and an equation with successor only in the starting model. In the
  extension we retain the arrow typing. The final paper spells out both
  inversion alternatives without assuming decidable subtyping. It separates
  the exact-extension condition for closed terms from the unsolvability
  requirement in the definition of simple easiness.
- **Lean.** A reader checked the order of the witnesses, the use of arbitrary
  environments, both atomic conventions, reflection to old types and the
  separation of the direct and conditional proofs. Following that review the
  [client tests](../scripts/Contracts.lean) also check `uniform_failure` and
  `Successor.obstruction`, require `Prior.heads` and `Prior.continuous` on
  the ADL route and have their own digest in the receipt. In a temporary
  copy changing $\exists T,Z\,\forall i$ to $\forall i\,\exists T,Z$ failed
  both signature checks. Excluding `Easy19.Successor` failed the dependency
  check at `Successor.apply_step`.
- **Prior work.** The literature reader checked the distinction between
  a common target, finitely many independent assignments and arbitrary
  sequences in a specified model class. We credited the application
  argument, isolated the contribution of ADL and limited the compactness
  discussion to the class justified by its assumptions. The
  [source notes](../sources/simultaneous.md) leave priority open.
- **Final reading.** After the edits, a reader compared the paper, README
  and research state with the combined statements. The reader confirmed
  the quantifiers and the new open question. We clarified that the type-gain
  theorem separately treats $M$ and a common extension for every $C(P)$,
  that the ADL premise is used twice and that checking signatures leaves
  external inputs explicit.

The [working revision](../output/pdf/TLCA-19.pdf) retains the two one-atom
tests and the restricted lower bound. Neither combined proof needs them.
There has been no external peer review.
