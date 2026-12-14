import Easy19.FilterProblem

/- A fixed point of a filter-easy head cannot be simple easy.
   This argument uses just the first two Scott tests. -/
namespace Easy19
open Tm Ty FilterTheory Readout

namespace Successor

def S := lam (step (var 2))

theorem closed : Closed S := ⟨Nat.zero_lt_succ _,Nat.lt_succ_self _⟩

theorem apply_step {t} (c : Closed t) : Beta (app S t) (step t) := by
  have h := Theory.beta (E := I) (N := I) (step (var 2)) t
  change Beta (app S t) (step (ren Nat.succ (ren Nat.succ t))) at h
  rw [c.ren_eq, c.ren_eq] at h
  exact h

/-- If an old type together with the zero test already entails the one
    test, the marker must be above top. No decidability of subtyping is used. -/
theorem gap {A} {R : Rules A} {w t a u} (v : Valid w R) (c : Closed t)
    (e : eqn R t (step t)) (h : Has R emptyBasis t u)
    (le : Below R (meet u (tag a 0)) (tag a 1)) : Below R top a := by
  have body := lam_observe v ((e _ _).mp h) top
  have one : Has R emptyBasis (step t) (tag a 1) := by
    apply Has.intro
    apply observe_mono v top (type_filter _ _ _) le _ (.refl _)
    exact ⟨body,fun sub => .intro (.weaken .top sub)⟩
  cases step_succ v one with
  | inl sub => exact sub
  | inr zero => exact step_zero v ((e _ _).mp (zero.closed_basis c emptyBasis))

/-- Only H : A₀ → A₁ is transported to the extension. The equation H = S
    is used in the starting model, and need not hold in the extension. -/
theorem collapse {w} {T : EITT w} {H t} (c : Closed t) (fix : Beta t (app H t))
    (head : eqn T.rules H S) (a : Ty T.Name) (ex : CanExtend T t (tag a 0)) :
    Below T.rules top a := by
  have r := beta_cong T.valid
  have e := r.trans (beta_in r fix) (r.trans (r.app head (r.refl t)) (beta_in r (apply_step c)))
  have arrow : Has T.rules emptyBasis H (arr (tag a 0) (tag a 1)) :=
    (head _ _).mpr (.intro (.intro (.intro (.elim (.var 0) (.var 2)))))
  have forced : ∀ (U : EITT w) (f : T.Name → U.Name), Conservative T.rules U.rules f →
      Has U.rules emptyBasis t ((tag a 0).map f) → Has U.rules emptyBasis t ((tag a 1).map f) := by
    intro U f cons zero
    have lifted : Has U.rules emptyBasis H ((arr (tag a 0) (tag a 1)).map f) :=
      arrow.transport (fun p q => (cons.2 p q).mp) (fun _ => rfl)
    exact (beta_in (beta_cong U.valid) fix emptyBasis _).mpr (.elim lifted zero)
  obtain ⟨u,h,le⟩ := ex.explain forced
  exact gap T.valid c e h le

/-- Attaining successor in one nontrivial model already suffices. -/
theorem obstruction {w} {T : EITT w} {H t} (k : ¬ eqn T.rules K F)
    (head : eqn T.rules H S) (fix : Beta t (app H t)) : ¬ Pointwise w t := by
  intro simple
  apply k
  intro Γ a
  have all := collapse (T := T) simple.1 fix head a (simple.2.2 T _)
  exact ⟨fun _ => .weaken .top all,fun _ => .weaken .top all⟩

end Successor

/-- Application to any fixed closed argument preserves filter easiness. -/
theorem FilterEasy.apply {w H P} (h : FilterEasy w H) (p : Closed P) :
    FilterEasy w (app H P) := by
  refine ⟨⟨h.1,p⟩,?_⟩
  intro N n
  obtain ⟨T,k,e⟩ := h.2 (lam N) (Scoped.weaken n)
  have r := beta_cong T.valid
  exact ⟨T,k,r.trans (r.app e (r.refl P)) (beta_in r (constant_beta n P))⟩

theorem FilterEasy.easy {w t} (h : FilterEasy w t) : Easy t := by
  refine ⟨h.1,?_⟩
  intro N n
  obtain ⟨T,k,e⟩ := h.2 N n
  exact consistency_test.mpr (fun d => k (d.minimal h.1 n (beta_cong T.valid) e))

/-- This holds for any closed beta fixed point, with either atomic convention. -/
theorem FilterEasy.fixed {w H t} (h : FilterEasy w H) (c : Closed t)
    (fix : Beta t (app H t)) : FilterEasy w t ∧ ¬ Pointwise w t := by
  refine ⟨⟨c,?_⟩,?_⟩
  · intro N n
    obtain ⟨T,k,e⟩ := h.2 (lam N) (Scoped.weaken n)
    exact ⟨T,k,(beta_cong T.valid).fixed_const fix n e⟩
  · obtain ⟨T,k,s⟩ := h.2 Successor.S Successor.closed
    exact Successor.obstruction (T := T) k s fix

/-- Both routes use one failed request for the entire sequence.
    The assignment model and the obstruction theory may differ. -/
theorem Simultaneous.Assignments.combined {w} (h : Simultaneous.Assignments w)
    (blocked : ∃ (T : EITT w) (z : Ty T.Name), ∀ i, ¬ CanExtend T (Sequence.E i) z) :
    Simultaneous.Combined w := by
  refine ⟨?_,blocked,fun _ _ ne => h.sequence.distinct ne,?_⟩
  · intro N n
    obtain ⟨T,⟨a,bad⟩,e⟩ := h N n
    have d := Simultaneous.separates_projections T.valid bad
    exact ⟨T,_,d.1,d.2,beta_cong T.valid,stable T.valid,FilterTheory.proper T.valid bad,
      e,fun ρ i => (e i).environment ρ⟩
  · intro i
    obtain ⟨S,z,failed⟩ := blocked
    have k : ¬ Pointwise w (Sequence.E i) := fun s => failed i (s.2.2 S z)
    have c : Closed (app omega (number i)) := ⟨omega_closed,Sequence.closed_number i⟩
    have f : FilterEasy w (Sequence.E i) := by
      refine ⟨fix_closed c,?_⟩
      intro N n
      obtain ⟨T,⟨a,bad⟩,e⟩ := h (fun _ => N) (fun _ => n)
      exact ⟨T,FilterTheory.proper T.valid bad,e i⟩
    exact ⟨f.1,fixed_unsolvable c (.push _ .start),f,f.easy,
      fun s => k (scheme_pointwise s),k,fun s => k (filter_iff.mp s)⟩

end Easy19
