import Easy19.Sequence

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

theorem number_tag {w} {R : Rules A} {a : Ty A}
    (v : Valid w R) (bad : ¬ Below R top a) (i j : Nat) (Γ : Basis A) :
    Has R Γ (number j) (tag a i) ↔ i = j := by
  induction i generalizing j Γ with
  | zero =>
    constructor
    · intro h
      cases j with
      | zero => rfl
      | succ j =>
        have h₁ := lam_inv v h
        have h₂ := lam_inv v h₁
        obtain ⟨p, f, _⟩ := application_generation h₂
        have le := var_inv f
        change Below R top (arr p a) at le
        exact False.elim (bad (top_arrow v le))
    · intro h
      cases h
      change Has R Γ (lam (lam (var 1))) (arr a (arr top a))
      exact .intro (.intro (.var 1))
  | succ i ih =>
    constructor
    · intro h
      cases j with
      | zero =>
        have h₁ := lam_inv v h
        have h₂ := lam_inv v h₁
        have le := var_inv h₂
        change Below R top a at le
        exact False.elim (bad le)
      | succ j =>
        have h₁ := lam_inv v h
        have h₂ := lam_inv v h₁
        obtain ⟨p, f, x⟩ := application_generation h₂
        have le := var_inv f
        change Below R (arr (tag a i) a) (arr p a) at le
        have out := output_or v le
        cases out with
        | inl htop => exact False.elim (bad htop)
        | inr hp =>
          have xtag := x.weaken hp
          have eq := (ih j _).mp xtag
          exact congrArg Nat.succ eq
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
    Has R Γ s c ↔ Has R Γ t c := by
  let ci : Closed I := Nat.zero_lt_succ _
  exact e.minimal ci ci b (b.refl I) Γ c

theorem read {A : Type} {w : Version} {R : Rules A} {a : Ty A}
    {N : Nat → Tm} (v : Valid w R) (bad : ¬ Below R top a)
    (n : ∀ i, Closed (N i))
    (beta : BetaCong (fun s t => ∀ Γ c, Has R Γ s c ↔ Has R Γ t c))
    (exactOmega : ∀ c, Has R emptyBasis omega c ↔
      Gen R (fun z => ∃ i B, Has R emptyBasis (N i) B ∧ z = seed a i B) c)
    (i : Nat) (Γ : Basis A) (c : Ty A) :
    Has R Γ (Sequence.E i) c ↔ Has R Γ (N i) c := by
  let H : Tm := app omega (number i)
  constructor
  · intro hE
    have unfold : Beta (Sequence.E i) (app H (Sequence.E i)) := by
      change Beta (fixTerm H) (app H (fixTerm H))
      exact Theory.lift (.refl I) (fix_unfold
        (H := H) ⟨omega_closed, Sequence.closed_number i⟩)
    have hfixed := (beta_has beta unfold Γ c).mp hE
    obtain ⟨q, hH, harg⟩ := application_generation hfixed
    obtain ⟨p, hO, hnum⟩ := application_generation hH
    have hO0 := hO.locality omega_closed emptyBasis
      (fun k hk => False.elim (Nat.not_lt_zero k hk))
    have fy : IsFilter R (Observe R q (Has R Γ (N i))) :=
      observe_filter v (p := q) (type_filter R Γ (N i))
    have good : ∀ d, Gen R (fun z =>
        ∃ k B, Has R emptyBasis (N k) B ∧ z = seed a k B) d →
        Observe R p (Observe R q (Has R Γ (N i))) d := by
      intro d gd
      induction gd with
      | all => exact True.intro
      | seed hs =>
        obtain ⟨k, B, hB, rfl⟩ := hs
        change Below R p (tag a k) →
          Observe R q (Has R Γ (N i)) (arr top B)
        intro hp
        have htag := hnum.weaken hp
        have eq := (number_tag v bad k i Γ).mp htag
        subst k
        have hBΓ := hB.basis (Δ := Γ) (fun _ => .all _)
        intro hq
        exact hBΓ
      | meet l r il ir => exact ⟨il, ir⟩
      | up h le ih => exact observe_mono v p fy le ih
    have hg := good _ (exactOmega _ |>.mp hO0)
    exact hg (.refl _) (.refl _)
  · intro hN
    have hN0 := hN.locality (n i) emptyBasis
      (fun k hk => False.elim (Nat.not_lt_zero k hk))
    have hs : Gen R (fun z =>
        ∃ k B, Has R emptyBasis (N k) B ∧ z = seed a k B) (seed a i c) :=
      .seed ⟨i, c, hN0, rfl⟩
    have hO0 := (exactOmega _).mpr hs
    have hE0 : Has R emptyBasis (fixTerm H) c := by
      apply fixed_forces (H := H) (a := top) (b := c)
      · intro Δ
        have hO := hO0.basis (Δ := Δ) (fun _ => .all _)
        have hnum := (number_tag v bad i i Δ).mpr rfl
        exact .elim hO hnum
      · exact .top
    exact hE0.basis (Δ := Γ) (fun _ => .all _)

end Easy19.Readout
