import Easy19.Readout

/- The two routes to simultaneous assignment use the same statements and
   elementary typing lemmas. No realization theorem is imported here. -/
namespace Easy19
open FilterTheory Tm

def InFilters (w : Version) (R : Tm → Tm → Prop) :=
  ∃ T : EITT w, R = eqn T.rules

def FilterEasy (w : Version) (t : Tm) :=
  Closed t ∧ ∀ H, Closed H → ∃ T : EITT w,
    ¬ eqn T.rules K F ∧ eqn T.rules t H

namespace Simultaneous
open Ty
variable {A B : Type}

theorem tag_map (f : A → B) (a : Ty A) (i) :
    (Readout.tag a i).map f = Readout.tag (a.map f) i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    change arr top (arr (arr ((Readout.tag a i).map f) (a.map f)) (a.map f)) =
      arr top (arr (arr (Readout.tag (a.map f) i) (a.map f)) (a.map f))
    rw [ih]

theorem retype {R S : Rules A} (le : ∀ a b, Below R a b → Below S a b)
    {Γ t c} (d : Has R Γ t c) : Has S Γ t c := by
  induction d with
  | var => exact .var _
  | top => exact .top
  | intro _ h => exact .intro h
  | elim _ _ l k => exact .elim l k
  | pair _ _ l k => exact .pair l k
  | weaken _ e h => exact .weaken h (le _ _ e)

/-- A concrete element of the difference of the two denotations. -/
theorem separates_projections {A : Type} {R : Rules A} {w : Version}
    (v : Valid w R) {a : Ty A} (bad : ¬ Below R Ty.top a) :
    denote R K emptyBasis (Ty.arr a (Ty.arr Ty.top a)) ∧
      ¬ denote R F emptyBasis (Ty.arr a (Ty.arr Ty.top a)) := by
  constructor
  · exact Has.denote (.intro (.intro (.var 1)))
  · intro d
    exact bad (var_inv (lam_inv v (lam_inv v (denote_has d))))

/-- Denotational statement with a single existential outside all indices.
    The same named type distinguishes the projections in that very model. -/
def SemanticAssignments (w : Version) :=
  ∀ N : Nat → Tm, (∀ i, Closed (N i)) →
    ∃ (T : EITT w) (c : Ty T.Name),
      denote T.rules K emptyBasis c ∧ ¬ denote T.rules F emptyBasis c ∧
      ∀ i b, denote T.rules (Sequence.E i) emptyBasis b ↔ denote T.rules (N i) emptyBasis b

/-- The common interface between a construction and its consequences. -/
def Assignments (w : Version) :=
  ∀ N : Nat → Tm, (∀ i, Closed (N i)) →
    ∃ T : EITT w, (∃ a, ¬ Below T.rules top a) ∧
      ∀ i, eqn T.rules (Sequence.E i) (N i)

theorem Assignments.semantic {w} (h : Assignments w) : SemanticAssignments w := by
  intro N n
  obtain ⟨T,⟨a,bad⟩,e⟩ := h N n
  have d := separates_projections T.valid bad
  exact ⟨T,_,d.1,d.2,fun i b => interpretation.trans ((e i emptyBasis b).trans interpretation.symm)⟩

theorem Assignments.sequence {w} (h : Assignments w) : EasyIn (InFilters w) Sequence.E := by
  refine ⟨fun i => fix_closed ⟨omega_closed,Sequence.closed_number i⟩,?_⟩
  intro N n
  obtain ⟨T,⟨a,bad⟩,e⟩ := h N n
  exact ⟨eqn T.rules,⟨T,rfl⟩,beta_cong T.valid,stable T.valid,FilterTheory.proper T.valid bad,e⟩

/-- One model and one separating type precede all indices and environments.
    A second model and one failed request work for all indices. -/
def Combined (w : Version) :=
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

end Simultaneous
end Easy19
