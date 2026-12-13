import Easy19.FilterLaws
import Easy19.Simultaneous
import Easy19.FilterTheory
import Easy19.Minimum

/- The main theorem. One countable theory per sequence of targets.
   The type system and the equality of terms are constructed explicitly. -/
namespace Easy19
open FilterTheory Simultaneous Tm

def InFilters (w : Version) (R : Tm → Tm → Prop) :=
  ∃ T : EITT w, R = eqn T.rules

def FilterEasy (w : Version) (t : Tm) :=
  Closed t ∧ ∀ H, Closed H → ∃ T : EITT w,
    ¬ eqn T.rules K F ∧ eqn T.rules t H

namespace Simultaneous

theorem omega_target (w : Version) {H} (h : Closed H) :
    eqn (model (single H) w).rules omega H := by
  intro Γ c
  constructor
  · intro d
    have k := d.locality omega_closed emptyBasis (fun i m => False.elim (Nat.not_lt_zero i m))
    exact ((unindexed H w c).mp k).basis (fun _ => .all _)
  · intro d
    have k := d.locality h emptyBasis (fun i m => False.elim (Nat.not_lt_zero i m))
    exact ((unindexed H w c).mpr k).basis (fun _ => .all _)

theorem omega_filter (w : Version) : FilterEasy w omega :=
  ⟨omega_closed, fun H h =>
    ⟨model (single H) w,FilterTheory.proper (model (single H) w).valid (proper_model _ _),
      omega_target w h⟩⟩

theorem original (w : Version) : FilterEasy w M := by
  refine ⟨M_closed,?_⟩
  intro H h
  obtain ⟨T,k,e⟩ := (omega_filter w).2 (lam H) (Scoped.weaken h)
  have r := beta_cong T.valid
  refine ⟨T,k,?_⟩
  exact r.trans (beta_in r (fix_unfold omega_closed))
    (r.trans (r.app e (r.refl M)) (beta_in r (constant_beta h M)))

/-- One filter model implements a given closed program on every closed input. -/
theorem family (w : Version) {G} (g : Closed G) :
    ∃ T : EITT w, ¬ eqn T.rules K F ∧
      ∀ P, Closed P → eqn T.rules (Family.code P) (app G P) := by
  have cg : Closed (Family.program G) := ⟨Scoped.weaken (Scoped.weaken g), Nat.lt_succ_self _⟩
  obtain ⟨T,k,e⟩ := (omega_filter w).2 _ cg
  exact ⟨T,k,fun P p => ((Family.run g).2 P p).minimal omega_closed cg (beta_cong T.valid) e⟩

theorem at_input (w : Version) {P} (p : Closed P) : FilterEasy w (Family.code P) := by
  refine ⟨(Family.witness p).1.1,?_⟩
  intro H h
  obtain ⟨T,k,e⟩ := family w (G := lam H) (Scoped.weaken h)
  have r := beta_cong T.valid
  exact ⟨T,k,r.trans (e P p) (beta_in r (constant_beta h P))⟩

theorem assignment (w : Version) {N : Nat → Tm} (n : ∀ i, Closed (N i)) (i : Nat) :
    eqn (theory N w).rules (Sequence.E i) (N i) :=
  Readout.read (theory N w).valid (nontrivial N w) n
    (beta_cong (theory N w).valid) (exact_types N w) i

/-- The same equations in every filter environment, including nonprincipal ones. -/
theorem environment (w : Version) {N : Nat → Tm} (n : ∀ i, Closed (N i))
    (ρ : Nat → Ty (theory N w).Name → Prop)
    (i : Nat) (c : Ty (theory N w).Name) :
    inEnv (theory N w).rules ρ (Sequence.E i) c ↔ inEnv (theory N w).rules ρ (N i) c := by
  constructor
  · rintro ⟨Γ,m,d⟩
    exact ⟨Γ,m,(assignment w n i Γ c).mp d⟩
  · rintro ⟨Γ,m,d⟩
    exact ⟨Γ,m,(assignment w n i Γ c).mpr d⟩

theorem sequence (w : Version) : EasyIn (InFilters w) Sequence.E := by
  refine ⟨fun i => fix_closed ⟨omega_closed,Sequence.closed_number i⟩,?_⟩
  intro N n
  let T := theory N w
  exact ⟨eqn T.rules,⟨T,rfl⟩,beta_cong T.valid,stable T.valid,
    FilterTheory.proper T.valid (nontrivial N w),assignment w n⟩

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

theorem semantic (w : Version) : SemanticAssignments w := by
  intro N n
  let T := theory N w
  have h := separates_projections T.valid (nontrivial N w)
  refine ⟨T,_,h.1,h.2,?_⟩
  intro i b
  exact interpretation.trans ((assignment w n i emptyBasis b).trans interpretation.symm)

theorem both :
    SemanticAssignments .primitive ∧ SemanticAssignments .derived :=
  ⟨semantic .primitive,semantic .derived⟩

theorem separation (w : Version) :
    SemanticAssignments w ∧ EasyIn (InFilters w) Sequence.E ∧
    (∀ i j, i ≠ j → ¬ Beta (Sequence.E i) (Sequence.E j)) ∧
    ∀ i, FilterEasy w (Sequence.E i) ∧ Easy (Sequence.E i) ∧ Unsolvable (Sequence.E i) ∧
      ¬ SimpleEasy (Sequence.E i) ∧ ¬ SimpleEasyCS (Sequence.E i) ∧
      ¬ FilterSimple w (Sequence.E i) :=
  ⟨semantic w,sequence w,fun _ _ ne => EasyIn.distinct (sequence w) ne,
    fun i => ⟨at_input w (Sequence.closed_number i),(Sequence.separation w).2.2 i⟩⟩

/-- One instance with infinitely many targets. Position zero gets K, all others F. -/
theorem example_targets (w : Version) :
    ∃ T : EITT w, ¬ eqn T.rules K F ∧ eqn T.rules (Sequence.E 0) K ∧
      ∀ i, eqn T.rules (Sequence.E (i+1)) F := by
  let N : Nat → Tm := fun i => Nat.casesOn i K (fun _ => F)
  have n : ∀ i, Closed (N i) := by
    intro i
    cases i with
    | zero => exact Nat.lt_succ_self _
    | succ => exact Nat.zero_lt_succ _
  let T := theory N w
  exact ⟨T,FilterTheory.proper T.valid (nontrivial N w),assignment w n 0,
    fun i => assignment w n (i+1)⟩

end Simultaneous
end Easy19
