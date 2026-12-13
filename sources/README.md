# Sources and scope of the search

Checked on 13 December 2026. The direct proof uses no downloaded code or library.
[SHA-256 records](sha256.txt) identify the copies consulted in the local-only cache. The papers are linked
at their original sites. Build and replay do not require the papers. The cache is excluded from the portable archive.

## Primary texts

- [TLCA Problem 19](https://tlca.di.unito.it/opltlca/opltlcasu26.html). Fabio Alessi
  and Mariangiola Dezani-Ciancaglini posed the question in 2002. The list records
  the 2010 announcement and the 2012 publication. Its summary of simple easiness
  is explicitly informal.
- [Giuseppe Jacopini](https://dblp.org/db/conf/lambda/lambda1975.html), *A condition for identifying two elements of whatever model
  of combinatory logic*, LNCS 37 (1975), 213–219. Attribution of the definition and
  the syntactic result for $\Omega$ follows [CS, p. 292](https://www.numdam.org/item/10.1051/ita/2012005.pdf#page=2)
  and the TLCA entry. I did not use the original 1975 proof as an assumption.
- Fabio Alessi and Stefania Lusin, [*Simple Easy Terms*](https://users.dimi.uniud.it/~fabio.alessi/folder/Pubblicazioni/simple-easy.pdf)
  (AL, ITRS 2002, ENTCS 70). Definitions 1.1–1.2, 1.5–1.6, 2.1–2.2, 3.1–3.3
  and 4.2, Theorems 2.3–2.4, 3.4–3.5 and 4.5, Lemmas 4.3–4.4.
  Also checked the [workshop version](https://www.doc.ic.ac.uk/~svb/ITRS02/ENTCS/entcs75102.pdf#page=9).
- Fabio Alessi, Mariangiola Dezani-Ciancaglini and Stefania Lusin,
  [*Intersection types and domain operators*](https://users.dimi.uniud.it/~fabio.alessi/folder/Pubblicazioni/adl.pdf)
  (ADL, TCS 316, 2004). Definitions 2, 8, 17, 18 and 20 and Theorems 19 and 22.
- Alberto Carraro and Antonino Salibra, [*Easy lambda-terms are not always simple*](https://www.numdam.org/item/10.1051/ita/2012005.pdf)
  (CS, RAIRO 46, 2012, 291–314, [DOI](https://doi.org/10.1051/ita/2012005)).
  Theorem 3.1 and Lemma 3.2, Definitions 3.6 and 3.8, Theorems 3.7 and 3.9,
  Proposition 5.6, Theorems 6.6 and 7.2, Lemmas 7.3 and 8.1–8.2, Theorem 8.3.
- Chantal Berline, Giulio Manzonetto and Antonino Salibra,
  [*The Visser topology of lambda calculus*](https://www.irif.fr/~gmanzone/papers/bms.pdf#page=5).
  Definition 3.1 and Proposition 3.2 specify Visser's intersection result for
  closed terms as well. It is external to the direct proof.

## Two readings of the atomic rule

In AL Definition 1.2(v) the comparison premises are in the axiom collection.
ADL Definition 2(5) spells out the extra axiom collection. Under that reading
(`primitive`), an inequality of two non-top atoms can be an extra axiom only
when every right branch has a left match using extra atomic inequalities.
The remarks following those definitions explain why **matched** codomains must be
constants. Arbitrary codomains are allowed in the equations. AL Definition 4.2
itself introduces a fresh atom with an arbitrary result type. Also see
[Alessi and Dezani-Ciancaglini, Definitions 2.2 and 3.10](https://users.dimi.uniud.it/~fabio.alessi/folder/Pubblicazioni/ad.pdf).

CS Definition 3.6(4) writes the comparisons as inequalities. `derived` reads
them in the generated preorder. Both versions use finite nonempty branch lists,
as in AL's indexing convention on p. 4. The one-atom test has a single branch.
For `primitive` it has no extra atomic comparison. For `derived` the branch
matches itself by reflexivity, so the presentation includes $a\le a$.
This edge contributes no new inequalities. All four combinations of the two
readings and the scheme or pointwise quantifiers fail, without identifying
the general classes of theories or assuming choice.

Types use binary syntax. Associativity and commutativity of meet follow up to
mutual inequality. Lists encode the finite meets, with no order-sensitive
comparison of branch positions. A type of names with an injection into the
naturals encodes a countable stock of non-top atoms. An injective change of names
presents the old constants as an actual subset of the extension, after renaming
the copied constants back to their old names. All type constructors commute with
this change. Reflection and preservation are required for every old pair.

## Later work and formalizations

- [Bucciarelli, Carraro and Salibra (2013)](https://arxiv.org/abs/1303.7329)
  study minimal theories by ultraproducts. Their discussion of easiness distinguishes
  model classes. [Bucciarelli, Carraro, Favro and Salibra (2014)](https://ceur-ws.org/Vol-1231/long4.pdf)
  explicitly discuss failure of filter easiness for the CS class and prove graph
  easiness for a family of mute terms. Also checked the metadata and abstract
  for the [subsequent journal article](https://doi.org/10.1016/j.tcs.2015.12.024).
  The institutional copy of that later article did not download.
- [Polonsky and Statman (2022)](https://lmcs.episciences.org/10065) cite CS
  for context in work on the inhabitants of intersection types. Their question
  concerns a different type system and separability of inhabitants.
- OpenAlex returned five citing records for [W1980508492](https://openalex.org/W1980508492).
  Semantic Scholar returned six for [the same paper](https://www.semanticscholar.org/paper/353a3154c28682679f178c6c2cb50c3f6f6b8367).
  These were separate metadata checks, with overlap. The lists were exhausted at those
  sizes. Web and arXiv searches included the authors, the title, simple easiness,
  explicit counterexamples, fixed points, `YΩ`, TLCA, Lean, and recent work through
  2026. These checks did not locate an earlier proof of this particular construction.
- GitHub connector searches for `"simple easiness"`, `"SimpleEasy"` and
  `"Easiness" "Carraro"` reviewed up to eight file links each, including irrelevant
  matches. No connector files were fetched. These broad results were capped.
  Follow-up GitHub CLI code searches limited to `.lean` for `"simple easiness"`,
  `"SimpleEasy"`, `"Carraro" "Salibra"`, `"Jacopini"`, `"EasyTerm"`,
  `"easy intersection type"` and `"TLCA" "easiness"` returned empty lists.
  A local Lean source search under Research found no earlier match.
  No exact prior Lean proof surfaced to pin or replay. Indexing, private work,
  alternate names, inaccessible sources and the limited search prevent any
  inference of priority from these negative searches.

## Prior work on sequences

- Chantal Berline and Antonino Salibra, [*Easiness in graph models*](https://doi.org/10.1016/j.tcs.2005.11.005)
  (TCS 354, 2006, 4–23). In the [HAL manuscript](https://hal.science/hal-00003751v2/document),
  see §2.2 for interpretation, §5.1 for flattening, Definitions 32–33 for orthogonal
  systems of representatives, and Theorem 37 and Corollary 38 for graph easiness.
  Their result works for any sequence with the required representatives. We use
  this general theorem with the [tests for Scott numerals](../Easy19/Graph.lean).
  Corollary 38 itself uses a different sequence of projections.
- Giulio Manzonetto and Antonino Salibra, [*From λ-calculus to universal algebra and back*](https://doi.org/10.1007/978-3-540-85238-4_39)
  (MFCS 2008, LNCS 5162, 479–490). See Lemma 5 and its proof in the
  [authors' PDF](https://www.irif.fr/~gmanzone/papers/mfcs08.pdf). They use
  Church numerals, finite selection and compactness for a consistent recursively
  enumerable base theory. We specialize to ordinary beta, assume a specified
  easy head, construct finite lookups for Scott numerals and prove consistency
  by eventual agreement. No choice or compactness theorem is used in Lean.

The sequence search covered easy sets, simultaneous equations, independent
assignments, easy sequences and graph models. Prior work already gives easy
sequences. The extra conclusions here concern failure of simple easiness at
every position, the explicit fixed-point construction, and the same inputs in
the two arguments. These checks do not settle novelty.

## Simultaneous filter easiness

[Alessi, Dezani-Ciancaglini and Lusin, Theorem 22](https://users.dimi.uniud.it/~fabio.alessi/folder/Pubblicazioni/adl.pdf#page=14)
is the relevant earlier realization method for simple easy terms. Definition 20
uses persistence through conservative extensions and detection at a stage of
a chain. [Alessi and Lusin](https://users.dimi.uniud.it/~fabio.alessi/folder/Pubblicazioni/simple-easy.pdf)
give the fresh-atom method for $\Omega$. The direct construction here specializes
to $\Omega$. Its condition is preservation under maps of single-entry
presentations. It does not establish equivalence of these conditions or a
formalization of the full ADL theorem.

The filter tags use the same zero/successor distinction as the separate
graph tests. The simultaneous assignment result uses the actual target
typings in the final theory. Follow-up searches combined filter easiness,
sequences, simultaneous assignments, simple easiness, intersection types
and filter models. This check is not proof of novelty. Earlier general
methods might also give the result after an appropriate specialization.
