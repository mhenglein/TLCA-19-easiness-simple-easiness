# The term can receive any type

Let $M=(\lambda x.\Omega\,(x\,x))(\lambda x.\Omega\,(x\,x))$ as in the
[direct proof](proof.md). For **every** EITT $T$ and old type $Z$ there is a
conservative extension $S$ with $S\vdash M:Z$. The same term fails exactness.

The construction adapts the fresh constant of
[Alessi and Lusin, Definition 4.2 and Lemma 4.3](https://users.dimi.uniud.it/~fabio.alessi/folder/Pubblicazioni/simple-easy.pdf#page=11).
They prove the stronger exactness property for $\Omega$. Here we only need to
give $\Omega$ one chosen type. We supply the details of reflection of old
inequalities and verify them in Lean.

## 1. Constructing the extension

Put $C=\top\to Z$. Add one fresh atom $\chi$ with the equation
$\chi\sim\chi\to C$. First keep all old atom comparisons and add no others.
In the primitive reading, a component comparison involving $\chi$ would have
to be an extra axiom. None is present. Every atom has a nonempty list of
branches, so no such match is vacuous. All old matches are unchanged.

In the generated-preorder reading, explicitly include each atomic comparison
whose right branches are all matched in this provisional preorder. Every such
comparison is derivable already. Unfold the left atom, project a matching arrow for
each right branch, use arrow variance, meet the results and fold the right atom.
Conversely each old atomic edge retains its matching branches by preservation.
Listing the matching comparisons therefore leaves the generated preorder unchanged.
The branch test still gives exactly the listed edges. This argument avoids defining
an axiom list in terms of its own unknown closure.

The injection $i$ tags each old atom with `some`. The new one is `none`.
Under $x:\chi$ the equation gives $x\,x:C$, so $\Delta:\chi\to C$
and $\Delta:\chi$. Therefore $\Omega:C$. Under $x:\top$ we have $x\,x:\top$,
which gives $D:\top\to Z$. Since $D:\top$, we get $M:Z$.

## 2. Why the provisional extension is conservative

Preserving old inequalities follows by induction on old derivations. Reflection needs
care. A derivation between old endpoints may pass through types containing $\chi$.

Define in the old language

$$
 U_0=\top,\qquad L_n=U_n\to C,\qquad U_{n+1}=L_n\to C.
$$

Since arrow domains reverse order, $U_{n+1}\le U_n$ and $L_n\le L_{n+1}$.
For any extended type $P$, let $\ell_n P$ replace positive occurrences of $\chi$
by $L_n$ and negative ones by $U_n$. Let $h_n P$ reverse these two choices.
Start positive and switch polarity on entering each arrow domain.
Structural induction gives $\ell_n P\le\ell_m P$ and $h_m P\le h_n P$ for $n\le m$.
Both maps fix old types.

**Claim.** For every provisional derivation $P\le Q$ and every $n$ there is an $m$ with

$$
 \ell_n P\le_T\ell_m Q \quad\text{and}\quad h_m P\le_T h_n Q .
$$

Increasing $m$ preserves both conclusions. Induct on the derivation.

- Old atom rules and their expansions are fixed. The meet laws, reflexivity, top
  and the arrow axioms work at the same index on both sides.
- For meet monotonicity, take a common later output index for the two premises.
  Arrow variance works in the same way, using the opposite half of the domain
  premise since entering a domain exchanges the maps.
- For $P\le R\le Q$, pass the lower inequality from $P$ through $R$ to $Q$.
  For the upper inequality start at $Q$ and choose indices in the reverse order.
  Raise the resulting two output indices to a common bound.
- For $\chi\le\chi\to C$ use $m=n+1$. This needs $L_n\le L_{n+1}$
  and $U_{n+1}=L_n\to C$. For the reverse inequality use $m=n$.
  This needs $L_n=U_n\to C$ and $U_{n+1}\le U_n$.

At old endpoints take $n=0$. Both maps erase the embedding, so the lower comparison
gives $P\le_T Q$. This proves reflection. See [Fresh.lean](../Easy19/Fresh.lean)
and [Gain.lean](../Easy19/Gain.lean).

## 3. A worked request

Use the old atom $a\sim a\to(a\to b)$ with $b=\top\to a$. Request $Z=a$.
The construction adds $\chi\sim\chi\to b$ and obtains $\Omega:b$ and $M:a$.
The **old** derivation of $\Omega:a\to b$ survives. Application generation on $M:a$
now forces $M:b$. The six-value test shows that $b$ lies outside the filter generated
by the old types and $a$. The extra type is unavoidable in every conservative
extension meeting the request, even if one chooses a different extension.

This distinction matters when reading the informal TLCA description.
The ability to acquire arbitrary types alone would classify this term incorrectly.

## 4. A different test from the published one

Reuse the five-value theory from the [family proof](family.md), with
$a\sim a\to b$ and $b=\top\to a$. Now $\Omega:b$, hence $M:a$.
But $I:a$ would give $I:a\to b$, and therefore $a\le b$ by inversion for
a typed abstraction. The table excludes this since $d$ is in $a$ and outside $b$.
Both conclusions survive in any conservative extension.

For the inversion, fix an input $P$ and a filter $X$. Test an arrow $U\to V$
by $P\le U\Rightarrow V\in X$. Test a meet by both components and an atom by its
expansion. The universal type passes. Induction shows that passing is preserved by
moving up the preorder. Atomic comparisons use the branch matches. With $X$ the
body typings under $x:P$, induction on an abstraction typing shows that its type
passes. Specialize to $I$ and $P=a$. Thus $I:a\to b$ implies
$x:a\vdash x:b$, which gives $a\le b$.

Finally use a single extension granting $a$ to every $C(P)$. The very same
type in the same theory distinguishes $M$ and every $C(P)$ from $I$.
Lean checks [the original comparison](../Easy19/Comparison.lean) and
[the uniform conclusion](../Easy19/Family.lean) directly.
Combining these facts with Carraro and Salibra's Proposition 5.6 and Lemma 8.1
puts all these closed terms outside their product downset. This last inference
uses the [published transfer argument](reconstruction.md).

## 5. A consequence for classes of models

Call a closed term $H$ easy for a class of models if every closed target can be
identified with $H$ in some nontrivial member of that class. Then $L_H$ of the
[direct proof](proof.md#2-why-the-equation-is-always-consistent) is easy for the
same class. Given $P$, use the model identifying $H$ with $\lambda u.P$.
The beta equation $L_H=H\,L_H$ forces $L_H=P$ there.

In particular $M$ is filter-easy. This follows from the published result
for $\Omega$ ([Alessi and Lusin, Theorems 3.5 and 4.5](https://users.dimi.uniud.it/~fabio.alessi/folder/Pubblicazioni/simple-easy.pdf)).
We also verify this conclusion directly in Lean. In the realization lemma
use as request all types of a closed target $H$ in the current presentation.
These typings persist under maps. They already form a filter, so the result is
$[\Omega]=[H]$ in a nontrivial model. Taking $H=\lambda u.P$ gives $[M]=[P]$.

Taking $H=\lambda p\,x.G\,p$ implements any one closed program $G$ on
the whole family in a single filter model. For every closed $P$ in that
model $[C(P)]=[G\,P]$. The sequence theorem goes further for the Scott
inputs by removing any need to compute their targets from a closed program.

The product family in Carraro and Salibra even excludes identification with
$K$ in the relevant nontrivial filter models. The explicit terms here admit
that identification.
