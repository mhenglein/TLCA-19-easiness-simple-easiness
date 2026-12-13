import Easy19.Syntax

/- Parallel reduction with one optional closed rewrite. No normalization premise. -/
namespace Easy19
open Tm

inductive Par (enabled : Prop) (N : Tm) : Tm → Tm → Prop where
  | var (i) : Par enabled N (.var i) (.var i)
  | app {t u v w} : Par enabled N t u → Par enabled N v w →
      Par enabled N (.app t v) (.app u w)
  | lam {t u} : Par enabled N t u → Par enabled N (.lam t) (.lam u)
  | beta {t t' u u'} : Par enabled N t t' → Par enabled N u u' →
      Par enabled N (.app (.lam t) u) (plug t' u')
  | replace : enabled → Closed N → Par enabled N omega N

namespace Par
variable {e : Prop} {N p q t u : Tm}

theorem refl (p : Tm) : Par e N p p := by
  induction p with
  | var i => exact .var i
  | app _ _ h k => exact .app h k
  | lam _ h => exact .lam h

theorem rename (h : Par e N p q) (r) : Par e N (ren r p) (ren r q) := by
  induction h generalizing r with
  | var i => exact .var _
  | app _ _ h k => exact .app (h r) (k r)
  | lam _ h => exact .lam (h (upR r))
  | beta _ _ h k => rw [ren_plug]; exact .beta (h (upR r)) (k r)
  | replace he hn => rw [hn.ren_eq]; exact .replace he hn

theorem lifted {s s' : Nat → Tm} (hs : ∀ i, Par e N (s i) (s' i)) :
    ∀ i, Par e N (up s i) (up s' i)
  | 0 => .var 0
  | i+1 => (hs i).rename Nat.succ

theorem subst (h : Par e N p q) {s s' : Nat → Tm} (hs : ∀ i, Par e N (s i) (s' i)) :
    Par e N (sub s p) (sub s' q) := by
  induction h generalizing s s' with
  | var i => exact hs i
  | app _ _ h k => exact .app (h hs) (k hs)
  | lam _ h => exact .lam (h (lifted hs))
  | beta _ _ h k => rw [sub_plug]; exact .beta (h (lifted hs)) (k hs)
  | replace he hn => rw [hn.sub_eq]; exact .replace he hn

theorem plug_congr (h : Par e N p q) (k : Par e N t u) :
    Par e N (plug p t) (plug q u) := by
  apply h.subst (s := single t) (s' := single u)
  intro i
  cases i with
  | zero => exact k
  | succ i => exact .var i

theorem xx_rigid (h : Par e N xx p) : p = xx := by
  cases h with
  | app h k => cases h; cases k; rfl

theorem delta_rigid (h : Par e N delta p) : p = delta := by
  cases h with
  | lam h => exact congrArg Tm.lam (xx_rigid h)

theorem omega_cases (h : Par e N omega p) : p = omega ∨ (p = N ∧ e ∧ Closed N) := by
  cases h with
  | app h k => exact .inl (appEq (delta_rigid h) (delta_rigid k))
  | beta h k => rw [xx_rigid h, delta_rigid k]; exact .inl rfl
  | replace he hn => exact .inr ⟨rfl, he, hn⟩

theorem to_replacement (h : Par e N omega p) (he : e) (hn : Closed N) : Par e N p N := by
  cases h.omega_cases with
  | inl eq => rw [eq]; exact .replace he hn
  | inr h => rw [h.1]; exact .refl _

theorem diamond (h : Par e N p q) (k : Par e N p t) :
    ∃ u, Par e N q u ∧ Par e N t u := by
  induction h generalizing t with
  | var i => cases k; exact ⟨_, .var _, .var _⟩
  | lam _ ih =>
    cases k with
    | lam k =>
      obtain ⟨_, h₁, h₂⟩ := ih k
      exact ⟨_, .lam h₁, .lam h₂⟩
  | app h₁ h₂ ih₁ ih₂ =>
    cases k with
    | app k₁ k₂ =>
      obtain ⟨_, l, r⟩ := ih₁ k₁
      obtain ⟨_, l', r'⟩ := ih₂ k₂
      exact ⟨_, .app l l', .app r r'⟩
    | beta k₁ k₂ =>
      obtain ⟨_, l, r⟩ := ih₁ (.lam k₁)
      obtain ⟨_, l', r'⟩ := ih₂ k₂
      cases h₁ with
      | lam h =>
        cases l with
        | lam l =>
          cases r with
          | lam r => exact ⟨_, .beta l l', r.plug_congr r'⟩
    | replace he hn => exact ⟨_, (Par.app h₁ h₂).to_replacement he hn, .refl _⟩
  | beta h₁ h₂ ih₁ ih₂ =>
    cases k with
    | app k₁ k₂ =>
      cases k₁ with
      | lam k₁ =>
        obtain ⟨_, l, r⟩ := ih₁ k₁
        obtain ⟨_, l', r'⟩ := ih₂ k₂
        exact ⟨_, l.plug_congr l', .beta r r'⟩
    | beta k₁ k₂ =>
      obtain ⟨_, l, r⟩ := ih₁ k₁
      obtain ⟨_, l', r'⟩ := ih₂ k₂
      exact ⟨_, l.plug_congr l', r.plug_congr r'⟩
    | replace he hn => exact ⟨_, (Par.beta h₁ h₂).to_replacement he hn, .refl _⟩
  | replace he hn => exact ⟨_, .refl _, k.to_replacement he hn⟩
end Par

inductive Steps (e : Prop) (N : Tm) : Tm → Tm → Prop where
  | refl (t) : Steps e N t t
  | cons {t u v} : Par e N t u → Steps e N u v → Steps e N t v

variable {e : Prop} {N p q t u : Tm}

namespace Steps
theorem one (h : Par e N p q) : Steps e N p q := .cons h (.refl _)

theorem trans (h : Steps e N p q) (k : Steps e N q t) : Steps e N p t := by
  induction h with
  | refl => exact k
  | cons s _ ih => exact .cons s (ih k)

theorem map (h : Steps e N p q) (f : Tm → Tm)
    (hf : ∀ {a b}, Par e N a b → Par e N (f a) (f b)) :
    Steps e N (f p) (f q) := by
  induction h with
  | refl => exact .refl _
  | cons s _ ih => exact .cons (hf s) ih

theorem app (h : Steps e N p q) (k : Steps e N t u) :
    Steps e N (.app p t) (.app q u) :=
  (h.map (fun x => .app x t) (fun s => .app s (.refl _))).trans
    (k.map (.app q) (fun s => .app (.refl _) s))

theorem strip (h : Steps e N p q) (k : Par e N p t) :
    ∃ u, Par e N q u ∧ Steps e N t u := by
  induction h generalizing t with
  | refl => exact ⟨_, k, .refl _⟩
  | cons s _ ih =>
    obtain ⟨_, a, b⟩ := s.diamond k
    obtain ⟨_, c, d⟩ := ih a
    exact ⟨_, c, .cons b d⟩

theorem confluent (h : Steps e N p q) (k : Steps e N p t) :
    ∃ u, Steps e N q u ∧ Steps e N t u := by
  induction h generalizing t with
  | refl => exact ⟨_, k, .refl _⟩
  | cons s _ ih =>
    obtain ⟨_, a, b⟩ := k.strip s
    obtain ⟨_, c, d⟩ := ih b
    exact ⟨_, c, .cons a d⟩
end Steps

def Join (e : Prop) (N t u : Tm) := ∃ v, Steps e N t v ∧ Steps e N u v

theorem theory_join {E P : Tm} (extra : Join e N E P) (h : Theory E P p q) :
    Join e N p q := by
  induction h with
  | refl t => exact ⟨t, .refl _, .refl _⟩
  | symm _ ih =>
    obtain ⟨_, a, b⟩ := ih
    exact ⟨_, b, a⟩
  | trans _ _ ih ik =>
    obtain ⟨_, a, b⟩ := ih
    obtain ⟨_, c, d⟩ := ik
    obtain ⟨_, l, r⟩ := b.confluent c
    exact ⟨_, a.trans l, d.trans r⟩
  | app _ _ ih ik =>
    obtain ⟨_, a, b⟩ := ih
    obtain ⟨_, c, d⟩ := ik
    exact ⟨_, a.app c, b.app d⟩
  | lam _ ih =>
    obtain ⟨_, a, b⟩ := ih
    exact ⟨_, a.map lam Par.lam, b.map lam Par.lam⟩
  | subst s _ ih =>
    obtain ⟨_, a, b⟩ := ih
    have hs : ∀ i, Par e N (s i) (s i) := fun _ => .refl _
    exact ⟨_, a.map (sub s) (fun h => h.subst hs), b.map (sub s) (fun h => h.subst hs)⟩
  | beta t u => exact ⟨_, .one (.beta (.refl _) (.refl _)), .refl _⟩
  | extra => exact extra

theorem Steps.rigid (h : Steps e N p q) (hp : ∀ {v}, Par e N p v → v = p) : q = p := by
  induction h with
  | refl => rfl
  | cons s _ ih =>
    cases hp s
    exact ih hp

theorem projections_distinct (h : Join e N K F) : False := by
  obtain ⟨v, a, b⟩ := h
  have hk : v = K := a.rigid (by
    intro _ s; cases s with | lam s => cases s with | lam s => cases s; rfl)
  have hf : v = F := b.rigid (by
    intro _ s; cases s with | lam s => cases s with | lam s => cases s; rfl)
  cases hk.symm.trans hf

theorem omega_easy : Easy omega := by
  refine ⟨omega_closed, ?_⟩
  intro N hn all
  have h : Join True N omega N := ⟨N, .one (.replace trivial hn), .refl _⟩
  exact projections_distinct (theory_join h (all K F))

end Easy19
