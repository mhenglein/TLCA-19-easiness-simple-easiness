import Easy19.FilterLaws
import Easy19.Simultaneous
import Easy19.Successor

/- The main theorem. One countable theory per sequence of targets.
   The type system and the equality of terms are constructed explicitly. -/
namespace Easy19
open FilterTheory Simultaneous Tm

namespace Simultaneous

theorem omega_target (w : Version) {H} (h : Closed H) :
    eqn (model (single H) w).rules omega H := by
  intro Γ c
  exact ⟨fun d => ((unindexed H w c).mp (d.closed_basis omega_closed emptyBasis)).basis (fun _ => .all _),
    fun d => ((unindexed H w c).mpr (d.closed_basis h emptyBasis)).basis (fun _ => .all _)⟩

theorem omega_filter (w : Version) : FilterEasy w omega :=
  ⟨omega_closed, fun H h =>
    ⟨model (single H) w,FilterTheory.proper (model (single H) w).valid (proper_model _ _),
      omega_target w h⟩⟩

theorem original (w : Version) : FilterEasy w M :=
  ((omega_filter w).fixed M_closed (fix_unfold omega_closed)).1

/-- The starting model and failed request can even be fixed before P
    and before the choice of a closed beta fixed point of Ω P. -/
theorem uniform_failure (w : Version) :
    ∃ (T : EITT w) (z : Ty T.Name), ∀ P t, Closed t →
      Beta t (app (app omega P) t) → ¬ CanExtend T t z := by
  let H := lam Successor.S
  let T := model (single H) w
  let a := Ty.atom (Registry.root (single H))
  have r := beta_cong T.valid
  have e : eqn T.rules omega H := omega_target w (Scoped.weaken Successor.closed)
  refine ⟨T,Readout.tag a 0,?_⟩
  intro P t c fix ex
  have head := r.trans (r.app e (r.refl P)) (beta_in r (constant_beta Successor.closed P))
  exact proper_model (single H) w (Successor.collapse (T := T) c fix head a ex)

/-- One filter model implements a given closed program on every closed input. -/
theorem family (w : Version) {G} (g : Closed G) :
    ∃ T : EITT w, ¬ eqn T.rules K F ∧
      ∀ P, Closed P → eqn T.rules (Family.code P) (app G P) := by
  have cg : Closed (Family.program G) := ⟨Scoped.weaken (Scoped.weaken g), Nat.lt_succ_self _⟩
  obtain ⟨T,k,e⟩ := (omega_filter w).2 _ cg
  exact ⟨T,k,fun P p => ((Family.run g).2 P p).minimal omega_closed cg (beta_cong T.valid) e⟩

theorem at_input (w : Version) {P} (p : Closed P) : FilterEasy w (Family.code P) :=
  let h := (omega_filter w).apply p
  (h.fixed (fix_closed h.1) (fix_unfold h.1)).1

theorem assignment (w : Version) {N : Nat → Tm} (n : ∀ i, Closed (N i)) (i : Nat) :
    eqn (theory N w).rules (Sequence.E i) (N i) :=
  Readout.read (theory N w).valid (nontrivial N w) n
    (beta_cong (theory N w).valid) (exact_types N w) i

/-- The same equations in every filter environment, including nonprincipal ones. -/
theorem environment (w : Version) {N : Nat → Tm} (n : ∀ i, Closed (N i))
    (ρ : Nat → Ty (theory N w).Name → Prop)
    (i : Nat) (c : Ty (theory N w).Name) :
    inEnv (theory N w).rules ρ (Sequence.E i) c ↔ inEnv (theory N w).rules ρ (N i) c :=
  (assignment w n i).environment ρ c

theorem assignments (w : Version) : Assignments w :=
  fun N n => ⟨theory N w,⟨_,nontrivial N w⟩,assignment w n⟩

/-- Direct simultaneous separation, with no external model-existence premise. -/
theorem combined (w : Version) : Combined w := by
  obtain ⟨T,z,fail⟩ := uniform_failure w
  apply (assignments w).combined
  refine ⟨T,z,?_⟩
  intro i
  have c : Closed (app omega (number i)) := ⟨omega_closed,Sequence.closed_number i⟩
  exact fail _ _ (fix_closed c) (fix_unfold c)

theorem sequence (w : Version) : EasyIn (InFilters w) Sequence.E :=
  (assignments w).sequence

theorem semantic (w : Version) : SemanticAssignments w :=
  (assignments w).semantic

theorem both :
    SemanticAssignments .primitive ∧ SemanticAssignments .derived :=
  ⟨semantic .primitive,semantic .derived⟩

theorem separation (w : Version) :
    SemanticAssignments w ∧ EasyIn (InFilters w) Sequence.E ∧
    (∀ i j, i ≠ j → ¬ Beta (Sequence.E i) (Sequence.E j)) ∧
    ∀ i, FilterEasy w (Sequence.E i) ∧ Easy (Sequence.E i) ∧ Unsolvable (Sequence.E i) ∧
      ¬ SimpleEasy (Sequence.E i) ∧ ¬ SimpleEasyCS (Sequence.E i) ∧
      ¬ FilterSimple w (Sequence.E i) := by
  refine ⟨semantic w,sequence w,(combined w).2.2.1,?_⟩
  intro i
  obtain ⟨_,u,f,e,_,_,k⟩ := (combined w).2.2.2 i
  obtain ⟨_,_,_,_,al,_,_⟩ := (combined .primitive).2.2.2 i
  obtain ⟨_,_,_,_,_,cs,_⟩ := (combined .derived).2.2.2 i
  exact ⟨f,e,u,al,cs,k⟩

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
