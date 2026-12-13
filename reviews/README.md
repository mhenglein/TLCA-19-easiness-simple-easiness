# Independent internal checks

13 December 2026. Two read-only agents reviewed the work in this thread.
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

## Checks beyond review

The [table checker](../scripts/table.py) compares both printed tables with
the Lean rows. It independently closes the type interpretations under meets
and arrows, checks the abstractions and tests the old-type obstruction on
all 14 sets for the original term and all 9 sets for the family.
See [the finite results](../results/table.txt). Lean proves the result by induction
on types independently of the script.
