import Easy19.Parallel

namespace Easy19
open Tm

/-- Replace the added equation with a derivation, preserving every rule. -/
theorem Theory.lift {E N P Q t u} (eq : Theory P Q E N) (h : Theory E N t u) :
    Theory P Q t u := by
  induction h with
  | refl => exact .refl _
  | symm _ ih => exact .symm ih
  | trans _ _ ih ik => exact .trans ih ik
  | app _ _ ih ik => exact .app ih ik
  | lam _ ih => exact .lam ih
  | subst s _ ih => exact .subst s ih
  | beta => exact .beta _ _
  | extra => exact eq

theorem Consistent.of_derivable {E N P Q} (h : Consistent E N) (eq : Theory E N P Q) :
    Consistent P Q := fun all => h (fun t u => Theory.lift eq (all t u))

/-- The fixed point is written after the head step of Curry's Y. -/
def arm (H : Tm) := lam (app H xx)
def fixTerm (H : Tm) := app (arm H) (arm H)

theorem fix_closed {H} (h : Closed H) : Closed (fixTerm H) :=
  let a : Closed (arm H) := ⟨Scoped.weaken h, delta_closed⟩
  ⟨a,a⟩

theorem fix_unfold {H E N} (h : Closed H) : Theory E N (fixTerm H) (app H (fixTerm H)) := by
  have t : Theory E N (fixTerm H)
      (app (sub (single (arm H)) H) (fixTerm H)) := .beta (app H xx) (arm H)
  rw [h.sub_eq] at t
  exact t

theorem fixed_easy {H} (h : Easy H) : Easy (fixTerm H) := by
  refine ⟨fix_closed h.1, ?_⟩
  intro P hp
  apply (h.2 (lam P) (Scoped.weaken hp)).of_derivable
  apply (fix_unfold h.1).trans
  apply (Theory.app Theory.extra (.refl (fixTerm H))).trans
  have e := Theory.beta (E := H) (N := lam P) P (fixTerm H)
  unfold plug at e
  rw [hp.sub_eq] at e
  exact e

theorem M_easy : Easy M := fixed_easy omega_easy

/-- With the optional rule switched off we recover ordinary beta joining. -/
theorem beta_join {t u} (h : Beta t u) : Join False I t u :=
  theory_join ⟨I, .refl _, .refl _⟩ h

theorem Neutral.step {t u} (h : Neutral t) (p : Par False I t u) : Neutral u := by
  induction h generalizing u with
  | head => cases p; exact .head _
  | more _ h ih =>
    cases p with
    | app l _ => exact .more _ (ih l)
    | beta => cases h
    | replace => cases h

theorem HeadNormal.step {t u} (h : HeadNormal t) (p : Par False I t u) : HeadNormal u := by
  induction h generalizing u with
  | body h => exact .body (h.step p)
  | bind _ ih => cases p with | lam b => exact .bind (ih b)

theorem HeadNormal.steps {t u} (h : HeadNormal t) (s : Steps False I t u) : HeadNormal u := by
  induction s with
  | refl => exact h
  | cons p _ ih => exact ih (h.step p)

/-- No contraction can cross the head of Ω followed by any list of arguments. -/
inductive OmegaHead : Tm → Prop where
  | start : OmegaHead omega
  | push {t} (u) : OmegaHead t → OmegaHead (app t u)

theorem omega_rigid {t} (s : Par False I omega t) : t = omega := by
  cases s.omega_cases with
  | inl h => exact h
  | inr h => exact h.2.1.elim

theorem OmegaHead.step {t u} (h : OmegaHead t) (s : Par False I t u) : OmegaHead u := by
  induction h generalizing u with
  | start => rw [omega_rigid s]; exact .start
  | push _ h ih =>
    cases s with
    | app p _ => exact .push _ (ih p)
    | beta => cases h
    | replace bad => cases bad

theorem OmegaHead.steps {t u} (h : OmegaHead t) (s : Steps False I t u) : OmegaHead u := by
  induction s with
  | refl => exact h
  | cons p _ ih => exact ih (h.step p)

theorem OmegaHead.no_head {t} (h : OmegaHead t) (n : HeadNormal t) : False := by
  induction h with
  | start => cases n with | body h => cases h with | more _ h => cases h
  | push _ _ ih => cases n with | body h => cases h with | more _ h => exact ih (.body h)

theorem fixed_unsolvable {H} (hc : Closed H) (h : OmegaHead H) : Unsolvable (fixTerm H) := by
  rintro ⟨t, n, eq⟩
  obtain ⟨_, l, r⟩ := beta_join ((fix_unfold hc).symm.trans eq)
  exact ((OmegaHead.push _ h).steps l).no_head (n.steps r)

theorem M_unsolvable : Unsolvable M := fixed_unsolvable omega_closed .start

end Easy19
