import Easy19.Fixed

/- Agreement with the definition as an intersection of all beta congruences.
   No substitution rule is postulated for a candidate congruence. -/
namespace Easy19
open Tm

structure BetaCong (R : Tm → Tm → Prop) : Prop where
  refl : ∀ t, R t t
  symm : ∀ {t u}, R t u → R u t
  trans : ∀ {t u v}, R t u → R u v → R t v
  app : ∀ {t u v w}, R t u → R v w → R (.app t v) (.app u w)
  lam : ∀ {t u}, R t u → R (.lam t) (.lam u)
  beta : ∀ t u, R (.app (.lam t) u) (plug t u)

theorem generated_cong (E N) : BetaCong (Theory E N) :=
  ⟨Theory.refl, Theory.symm, Theory.trans, Theory.app, Theory.lam, Theory.beta⟩

theorem Theory.minimal {E N t u} (c : Closed E) (d : Closed N) (h : Theory E N t u)
    {R} (r : BetaCong R) (extra : R E N) : R t u := by
  have aux : ∀ s, R (sub s t) (sub s u) := by
    induction h with
    | refl => exact fun _ => r.refl _
    | symm _ ih => exact fun s => r.symm (ih s)
    | trans _ _ l k => exact fun s => r.trans (l s) (k s)
    | app _ _ l k => exact fun s => r.app (l s) (k s)
    | lam _ ih => exact fun s => r.lam (ih (up s))
    | subst p _ ih =>
      intro s
      rw [ss _ (q := fun i => sub s (p i)) (fun _ => rfl),
          ss _ (q := fun i => sub s (p i)) (fun _ => rfl)]
      exact ih _
    | beta t u =>
      intro s
      rw [sub_plug]
      exact r.beta (sub (up s) t) (sub s u)
    | extra =>
      intro s
      rw [c.sub_eq, d.sub_eq]
      exact extra
  have idSub (x) : sub var x = x := sub_vars _ (fun _ => rfl)
  have k := aux var
  rw [idSub, idSub] at k
  exact k

theorem theory_iff {E N t u} (c : Closed E) (d : Closed N) :
    Theory E N t u ↔ ∀ R, BetaCong R → R E N → R t u :=
  ⟨fun h _ r e => h.minimal c d r e, fun h => h _ (generated_cong E N) .extra⟩

theorem proj_left {E N} (x y) : Theory E N (app (app K x) y) x := by
  apply (Theory.app (.beta (.lam (.var 1)) x) (.refl y)).trans
  have eq : plug (ren Nat.succ x) y = x :=
    (sr x (s := single y) (r := Nat.succ) (p := var) (fun _ => rfl)).trans
      (sub_vars _ (fun _ => rfl))
  have h := Theory.beta (E := E) (N := N) (ren Nat.succ x) y
  rw [eq] at h
  exact h

theorem proj_right {E N} (x y) : Theory E N (app (app F x) y) y :=
  .trans (.app (.beta (.lam (.var 0)) x) (.refl y)) (.beta (.var 0) y)

theorem consistency_test {E N} : Consistent E N ↔ ¬ Theory E N K F := by
  constructor
  · intro c bad
    apply c
    intro x y
    exact .trans (proj_left x y).symm
      (.trans (.app (.app bad (.refl x)) (.refl y)) (proj_right x y))
  · exact fun h all => h (all K F)

theorem easy_beta {t u} (hu : Closed u) (e : Beta t u) (h : Easy t) : Easy u := by
  refine ⟨hu, ?_⟩
  intro n hn
  have eq : Theory t n t u := Theory.lift (.refl I) e
  exact (h.2 n hn).of_derivable (.trans eq.symm .extra)

end Easy19
