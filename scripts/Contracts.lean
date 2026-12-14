import Lean
import Easy19

/- Regression checks outside the library. Read the statement as a client
   would, independently of the definition of Simultaneous.Combined. -/
open Easy19 Easy19.FilterTheory Easy19.Tm

def expected (w : Version) :=
  (∀ N : Nat → Tm, (∀ i, Closed (N i)) →
    ∃ (T : EITT w) (c : Ty T.Name),
      denote T.rules K emptyBasis c ∧ ¬ denote T.rules F emptyBasis c ∧
      BetaCong (eqn T.rules) ∧ Stable (eqn T.rules) ∧ ¬ eqn T.rules K F ∧
      (∀ i, eqn T.rules (Sequence.E i) (N i)) ∧
      ∀ ρ i b, inEnv T.rules ρ (Sequence.E i) b ↔ inEnv T.rules ρ (N i) b) ∧
  (∃ (T : EITT w) (z : Ty T.Name), ∀ i, ¬ CanExtend T (Sequence.E i) z) ∧
  (∀ i j, i ≠ j → ¬ Beta (Sequence.E i) (Sequence.E j)) ∧
  ∀ i, Closed (Sequence.E i) ∧ Unsolvable (Sequence.E i) ∧
    FilterEasy w (Sequence.E i) ∧ Easy (Sequence.E i) ∧
    ¬ ByScheme w (Sequence.E i) ∧ ¬ Pointwise w (Sequence.E i) ∧ ¬ FilterSimple w (Sequence.E i)

example : ∀ w, expected w := Simultaneous.combined
example : Prior.ADL22Omega → ∀ w, expected w := Prior.combined
example {w H t} : FilterEasy w H → Closed t → Beta t (app H t) →
    FilterEasy w t ∧ ¬ Pointwise w t := FilterEasy.fixed

example (w : Version) :
    ∃ (T : EITT w) (z : Ty T.Name), ∀ P t, Closed t →
      Beta t (app (app omega P) t) → ¬ CanExtend T t z :=
  Simultaneous.uniform_failure w

example {w} {T : EITT w} {H t} : ¬ eqn T.rules K F → eqn T.rules H Successor.S →
    Beta t (app H t) → ¬ Pointwise w t := Successor.obstruction (T := T)

example : Graph.GraphInput → ∀ w, EasyIn Graph.InGraph Sequence.E ∧
    ∀ i, ¬ FilterSimple w (Sequence.E i) := Graph.conditional

open Easy19.Reconstruction in
example {w P} : ProductInputs w P → Visser → CoRE Easy →
    InhabitedClosed (Both Easy (X P)) ∧ CoRE (Both Easy (X P)) ∧
    (∀ t, Both Easy (X P) t → Easy t ∧ ¬ Pointwise w t ∧ ¬ CanIdentifyK w t) ∧ ¬ X P M :=
  conditional

open Lean Elab Command

/-- Follow referenced library constants, including proof bodies. Module imports
    alone cannot distinguish a dependency from an unused alternative proof. -/
def reaches (root : Name) : CommandElabM NameSet := do
  let env ← getEnv
  let mut todo := [root]
  let mut seen : NameSet := {}
  while let n :: ns := todo do
    todo := ns
    if seen.contains n then continue
    seen := seen.insert n
    let some ci := env.find? n | throwError "No declaration for {n}"
    for d in ci.getUsedConstantsAsSet do
      if (`Easy19).isPrefixOf d then todo := d :: todo
  return seen

def checkRoute (root : Name) (needed excluded : List Name) : CommandElabM Unit := do
  let deps ← reaches root
  for name in needed do
    unless deps.contains name do throwError "{root} missing dependency {name}"
  for name in deps do
    if excluded.any (fun pre => pre.isPrefixOf name) then
      throwError "{root} unexpectedly uses {name}"

run_cmd do
  let common := [``Readout.select, ``Successor.collapse, ``CanExtend.explain]
  let separate := [`Easy19.Test, `Easy19.Graph, `Easy19.Reconstruction]
  checkRoute ``Simultaneous.combined (``Registry.realization :: common) (`Easy19.Prior :: separate)
  checkRoute ``Prior.combined (``Prior.ADL22Omega :: ``Prior.heads :: ``Prior.continuous :: common) (`Easy19.Registry :: separate)
  checkRoute ``FilterEasy.fixed [``Successor.collapse] (`Easy19.Prior :: `Easy19.Registry :: separate)
