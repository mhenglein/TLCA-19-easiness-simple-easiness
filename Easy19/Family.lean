import Easy19.Gain
import Easy19.Congruence

/- A family of explicit witnesses. The finite test is independent of the
   contents of the argument. The input may itself diverge. -/
namespace Easy19
open Tm Ty

theorem apply_easy {H P} (e : Easy H) (p : Closed P) : Easy (app H P) := by
  refine ⟨⟨e.1, p⟩, ?_⟩
  intro N n
  apply (e.2 (lam N) (Scoped.weaken n)).of_derivable
  apply (Theory.app Theory.extra (.refl P)).trans
  have eq := Theory.beta (E := H) (N := lam N) N P
  unfold plug at eq
  rw [n.sub_eq] at eq
  exact eq

theorem OmegaHead.easy {H} (h : OmegaHead H) (c : Closed H) : Easy H := by
  induction h with
  | start => exact omega_easy
  | push _ _ ih => exact apply_easy (ih c.1) c.2

theorem OmegaHead.gain {w H} (h : OmegaHead H) (T : EITT w) (c : Ty T.Name) :
    CanType T H c := by
  induction h generalizing c with
  | start => exact Fresh.give_omega T c
  | push _ _ ih =>
    obtain ⟨U, i, cons, f⟩ := ih (arr top c)
    exact ⟨U, i, cons, .elim f .top⟩

/-- Every ordinary parallel step is a beta equality. -/
theorem Par.beta_eq {p q} (h : Par False I p q) : Beta p q := by
  induction h with
  | var i => exact .refl _
  | app _ _ l r => exact .app l r
  | lam _ l => exact .lam l
  | beta _ _ l r => exact .trans (.app (.lam l) r) (.beta _ _)
  | replace bad => cases bad

theorem OmegaHead.split {H P t} (h : OmegaHead H) (s : Steps False I (app H P) t) :
    ∃ J Q, t = app J Q ∧ Beta H J ∧ Beta P Q := by
  generalize eq : app H P = u at s
  induction s generalizing H P with
  | refl => exact ⟨_, _, eq.symm, .refl _, .refl _⟩
  | cons step _ ih =>
    cases eq
    cases step with
    | app l r =>
      obtain ⟨J,Q,e,g,k⟩ := ih (h.step l) rfl
      exact ⟨J,Q,e,l.beta_eq.trans g,r.beta_eq.trans k⟩
    | beta => cases h
    | replace bad => cases bad

/-- Beta equality cancels the final application when both heads are Ω-spines. -/
theorem OmegaHead.cancel {H J P Q} (h : OmegaHead H) (j : OmegaHead J)
    (e : Beta (app H P) (app J Q)) : Beta H J ∧ Beta P Q := by
  obtain ⟨_,l,r⟩ := beta_join e
  obtain ⟨_,_,rfl,a,b⟩ := h.split l
  obtain ⟨_,_,eq,c,d⟩ := j.split r
  cases eq
  exact ⟨a.trans c.symm, b.trans d.symm⟩

theorem fixed_reflects {H J} (h : OmegaHead H) (j : OmegaHead J)
    (p : Closed H) (q : Closed J) (e : Beta (fixTerm H) (fixTerm J)) : Beta H J :=
  (h.cancel j ((fix_unfold p).symm.trans (e.trans (fix_unfold q)))).1

namespace Family

def code (P : Tm) := fixTerm (app omega P)

theorem no_pointwise (w : Version) (P) : ¬ Pointwise w (code P) :=
  fun h => Test.Unary.impossible w P (h.2.2 (Test.singleTheory w Test.b) Test.a)

/-- One conservative extension gives the requested type to every code. -/
theorem uniform_gain {w} (T : EITT w) (c : Ty T.Name) :
    ∃ (U : EITT w) (i : T.Name → U.Name), Conservative T.rules U.rules i ∧
      ∀ P, Has U.rules emptyBasis (code P) (c.map i) := by
  obtain ⟨U, i, cons, f⟩ := Fresh.give_omega T (arr top (arr top c))
  exact ⟨U, i, cons, fun _ => fix_typed (.elim f .top)⟩

/-- A single type in a single extension distinguishes M and every code from I. -/
theorem uniform_outside (w : Version) :
    ∃ (U : EITT w) (c : Ty U.Name), Has U.rules emptyBasis M c ∧
      (∀ P, Has U.rules emptyBasis (code P) c) ∧ ¬ Has U.rules emptyBasis I c := by
  obtain ⟨U, i, cons, all⟩ := uniform_gain (Comparison.second w) Test.a
  have pair := Comparison.survives U i cons
  exact ⟨U, _, pair.1, all, pair.2⟩

theorem outside_bound (w : Version) (P) : ¬ UnderIdentity w (code P) := by
  obtain ⟨U,c,_,all,no⟩ := uniform_outside w
  exact fun h => no (h U c (all P))

theorem separation {P} (p : Closed P) (w : Version) :
    Easy (code P) ∧ Unsolvable (code P) ∧
    (∀ (T : EITT w) c, CanType T (code P) c) ∧
    ¬ ByScheme w (code P) ∧ ¬ Pointwise w (code P) ∧ ¬ FilterSimple w (code P) := by
  have head : Closed (app omega P) := ⟨omega_closed, p⟩
  have spine : OmegaHead (app omega P) := .push _ .start
  have bad := no_pointwise w P
  refine ⟨fixed_easy (spine.easy head), fixed_unsolvable head spine, ?_,
    fun s => bad (scheme_pointwise s), bad, fun s => bad (filter_iff.mp s)⟩
  intro T c
  obtain ⟨U, i, cons, f⟩ := uniform_gain T c
  exact ⟨U, i, cons, f P⟩

theorem witness {P} (p : Closed P) : Easy (code P) ∧ ¬ SimpleEasy (code P) ∧
    ¬ SimpleEasyCS (code P) :=
  ⟨(separation p .primitive).1, fun h => no_pointwise _ P (scheme_pointwise h),
    no_pointwise .derived P⟩

/-- The input is recovered after unfolding once, even for non-normalizing terms. -/
theorem beta_iff {P Q} (p : Closed P) (q : Closed Q) :
    Beta (code P) (code Q) ↔ Beta P Q := by
  constructor
  · intro e
    have k := fixed_reflects (.push P .start) (.push Q .start)
      ⟨omega_closed,p⟩ ⟨omega_closed,q⟩ e
    exact (OmegaHead.start.cancel .start k).2
  · intro e
    have k : Beta (arm (app omega P)) (arm (app omega Q)) :=
      .lam (.app (.app (.refl omega) e) (.refl _))
    exact .app k k

end Family
end Easy19
