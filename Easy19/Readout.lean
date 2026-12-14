import Easy19.FilterTheory

namespace Easy19.Readout

open Easy19
open Easy19.Tm
open Easy19.Ty

variable {A : Type}

def tag (a : Ty A) : Nat → Ty A
  | 0 => arr a (arr top a)
  | i + 1 => arr top (arr (arr (tag a i) a) a)

def seed (a : Ty A) (i : Nat) (B : Ty A) : Ty A :=
  arr (tag a i) (arr top B)

def output (R : Rules A) (a p : Ty A) (i : Nat) (B : Ty A) : Prop :=
  Below R top B ∨ Below R p (tag a i)

theorem output_filter (R : Rules A) (a p : Ty A) (i : Nat) :
    IsFilter R (output R a p i) := by
  constructor
  · exact Or.inl (.refl _)
  · intro b c hb hc
    cases hb with
    | inl hb =>
      cases hc with
      | inl hc => exact Or.inl (.trans (.idem _) (.mono hb hc))
      | inr hc => exact Or.inr hc
    | inr hb => exact Or.inr hb
  · intro b c hb le
    cases hb with
    | inl hb => exact Or.inl (hb.trans le)
    | inr hb => exact Or.inr hb

theorem output_or {w} (v : Valid w R) {a p : Ty A} {i : Nat}
    (le : Below R (arr (tag a i) a) (arr p a)) :
    Below R top a ∨ Below R p (tag a i) := by
  have source : Observe R p (output R a p i) (arr (tag a i) a) := by
    intro h
    exact Or.inr h
  have target := observe_mono v p (output_filter R a p i) le source
  exact target (.refl _)

theorem top_arrow {w} (v : Valid w R) {a p : Ty A}
    (le : Below R top (arr p a)) : Below R top a := by
  have target := observe_mono v p (principal_filter R top) le True.intro
  exact target (.refl _)

theorem observe_filter {w} (v : Valid w R) {p : Ty A} {X : Ty A → Prop}
    (f : IsFilter R X) : IsFilter R (Observe R p X) := by
  constructor
  · exact True.intro
  · intro a b h k
    exact ⟨h, k⟩
  · intro a b h le
    exact observe_mono v p f le h

/-- Scott successor with the argument already substituted under the binders. -/
def step (t : Tm) := lam (lam (app (var 0) t))

theorem step_zero {w} {R : Rules A} {a : Ty A} {t Γ} (v : Valid w R)
    (h : Has R Γ (step t) (tag a 0)) : Below R top a := by
  obtain ⟨_, f, _⟩ := application_generation (lam_inv v (lam_inv v h))
  exact top_arrow v (var_inv f)

theorem step_succ {w} {R : Rules A} {a : Ty A} {t Γ i} (v : Valid w R)
    (h : Has R Γ (step t) (tag a (i+1))) :
    Below R top a ∨ Has R (push (arr (tag a i) a) (push top Γ)) t (tag a i) := by
  obtain ⟨_, f, x⟩ := application_generation (lam_inv v (lam_inv v h))
  exact (output_or v (var_inv f)).imp_right (fun le => x.weaken le)

theorem number_tag {w} {R : Rules A} {a : Ty A}
    (v : Valid w R) (bad : ¬ Below R top a) (i j : Nat) (Γ : Basis A) :
    Has R Γ (number j) (tag a i) ↔ i = j := by
  induction i generalizing j Γ with
  | zero =>
    constructor
    · intro h
      cases j with
      | zero => rfl
      | succ j => exact False.elim (bad (step_zero v h))
    · intro h
      cases h
      change Has R Γ (lam (lam (var 1))) (arr a (arr top a))
      exact .intro (.intro (.var 1))
  | succ i ih =>
    constructor
    · intro h
      cases j with
      | zero => exact False.elim (bad (var_inv (lam_inv v (lam_inv v h))))
      | succ j =>
        exact congrArg Nat.succ ((ih j _).mp ((step_succ v h).resolve_left bad))
    · intro h
      cases h
      change Has R Γ (lam (lam (app (var 0) (number i))))
        (arr top (arr (arr (tag a i) a) a))
      have x : Has R (push (arr (tag a i) a) (push top Γ))
          (number i) (tag a i) := (ih i _).mpr rfl
      exact .intro (.intro (.elim (.var 0) x))

theorem beta_has {R : Rules A}
    (b : BetaCong (fun s t => ∀ Γ c, Has R Γ s c ↔ Has R Γ t c))
    {s t : Tm} (e : Beta s t) (Γ : Basis A) (c : Ty A) :
    Has R Γ s c ↔ Has R Γ t c :=
  beta_in b e Γ c

/-- Upper bound on the generators, allowing any proper marker. -/
def permitted (R : Rules A) (V : Nat → Tm) (d : Ty A) :=
  Below R top d ∨ ∃ i a b, ¬ Below R top a ∧ Has R emptyBasis (V i) b ∧
    Below R (arr (tag a i) b) d

/-- The same observation reads both the direct request and the ADL predicate.
    Each route supplies the lower inclusion using its own generators. -/
theorem select {R : Rules A} {w V} (v : Valid w R) (n : ∀ i, Closed (V i))
    (upper : ∀ d, Has R emptyBasis omega d → Gen R (permitted R V) d)
    (lower : ∀ i b, Has R emptyBasis (V i) b → Has R emptyBasis (app omega (number i)) b)
    (i : Nat) : FilterTheory.eqn R (app omega (number i)) (V i) := by
  intro Γ c
  constructor
  · intro d
    obtain ⟨p,f,u⟩ := application_generation d
    have test := observe_filter v (p := p) (type_filter R Γ (V i))
    have safe : ∀ b, permitted R V b → Observe R p (Has R Γ (V i)) b := by
      intro b h
      cases h with
      | inl le => exact test.up test.all le
      | inr h =>
        obtain ⟨j,a,B,bad,t,le⟩ := h
        apply test.up _ le
        intro sub
        cases (number_tag v bad j i Γ).mp (u.weaken sub)
        exact t.basis (fun _ => .all _)
    exact (upper _ (f.closed_basis omega_closed emptyBasis)).into test safe (.refl _)
  · intro d
    exact (lower i c (d.closed_basis (n i) emptyBasis)).basis (fun _ => .all _)

/-- The direct generators give precisely the constant function λx.Nᵢ at sᵢ. -/
theorem head {w} {R : Rules A} {a : Ty A} {N : Nat → Tm}
    (v : Valid w R) (bad : ¬ Below R top a) (n : ∀ i, Closed (N i))
    (exactOmega : ∀ c, Has R emptyBasis omega c ↔
      Gen R (fun z => ∃ i B, Has R emptyBasis (N i) B ∧ z = seed a i B) c)
    (i : Nat) : FilterTheory.eqn R (app omega (number i)) (lam (N i)) := by
  let V := fun j => lam (N j)
  apply select (V := V) v (fun j => Scoped.weaken (n j)) _ _ i
  · intro c h
    apply ((exactOmega c).mp h).into (gen_filter _ _)
    rintro _ ⟨j,b,t,rfl⟩
    exact .seed (.inr ⟨j,a,arr top b,bad,.intro (t.basis (fun _ => .all _)),.refl _⟩)
  · intro j c h
    have g := h.denote
    change Gen R (fun z => ∃ p b, z = arr p b ∧ denote R (N j) (push p emptyBasis) b) c at g
    apply g.into (type_filter _ _ _)
    rintro _ ⟨p,b,rfl,t⟩
    have u := (denote_has t).closed_basis (n j) emptyBasis
    have f := (exactOmega (seed a j b)).mpr (.seed ⟨j,b,u,rfl⟩)
    exact .weaken (.elim f ((number_tag v bad j j _).mpr rfl)) (.arrow (.all _) (.refl _))

theorem read {A : Type} {w : Version} {R : Rules A} {a : Ty A}
    {N : Nat → Tm} (v : Valid w R) (bad : ¬ Below R top a)
    (n : ∀ i, Closed (N i))
    (beta : BetaCong (fun s t => ∀ Γ c, Has R Γ s c ↔ Has R Γ t c))
    (exactOmega : ∀ c, Has R emptyBasis omega c ↔
      Gen R (fun z => ∃ i B, Has R emptyBasis (N i) B ∧ z = seed a i B) c)
    (i : Nat) (Γ : Basis A) (c : Ty A) :
    Has R Γ (Sequence.E i) c ↔ Has R Γ (N i) c :=
  beta.fixed_const (fix_unfold (H := app omega (number i)) ⟨omega_closed,Sequence.closed_number i⟩)
    (n i) (head v bad n exactOmega i) Γ c

end Easy19.Readout
