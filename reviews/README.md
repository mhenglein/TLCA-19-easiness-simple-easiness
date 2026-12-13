# Independent internal checks

13 December 2026. Two read-only agents reviewed the work in this thread.
These are internal reviews. No author, referee or other external reviewer was contacted.
The reviewers inspected the mathematics and code. The main session ran the compiled
checks recorded [here](../results/replay.txt).

## Mathematical review

- The reviewer independently worked through the exactness obstruction, the derivation
  of $M:b$ from $M:a$, the six-value table and the invariant for every old type.
  They confirmed the one-atom presentation. The symbol $b$ must denote $\top\to a$
  in this construction.
- They required a restricted soundness proof for the two needed abstraction rows.
  [Test.lean](../Easy19/Test.lean) supplies it through `Eval`, `sound_has` and `eval_M`.
  Nobody assumes a finite model of all lambda terms.
- In a second pass they checked the second theory, the polarity and index choices in
  the fresh extension, and the proof that saturating the edge list preserves order.
  They distinguished the universal EITT bound from the separate product-transfer input.
- They reviewed all three mathematical notes, including the calculation with $K,I$
  and the eta expansion on p. 312. The final text limits the constant-domain condition
  to branches in atom equations, spells out preservation of head shape, and names the
  external product transfer. We do not classify $M$ as mute or root-active. Its
  unfolded form has a looping term on the left of an application.

## Lean review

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

## Checks beyond review

The [table checker](../scripts/table.py) reads the printed rows and compares them
with the Lean rows. It independently calculates the closure of the sets interpreting
$\top$ and $a$ under meet and arrow, checks both abstraction identities, and tests
the old-type obstruction on all 14 resulting sets. See the [results](../results/table.txt).
The proof by induction in Lean remains valid without this script.
