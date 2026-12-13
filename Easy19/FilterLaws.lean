import Easy19.Observation

/- Compositional semantics on arbitrary filter environments, proved
   directly from typing. Equality of filters is pointwise equivalence. -/
namespace Easy19.FilterLaws
open Ty Tm
variable {A : Type} {R : Rules A} {ρ : Nat → Ty A → Prop}

def extendEnv (X : Ty A → Prop) (ρ : Nat → Ty A → Prop) : Nat → Ty A → Prop
  | 0 => X
  | i+1 => ρ i

theorem compatible (hρ : ∀ i, IsFilter R (ρ i)) {t u a b}
    (l : inEnv R ρ t a) (r : inEnv R ρ u b) :
    ∃ Γ, (∀ i, ρ i (Γ i)) ∧ Has R Γ t a ∧ Has R Γ u b := by
  obtain ⟨Γ,m,d⟩ := l
  obtain ⟨Δ,n,e⟩ := r
  exact ⟨fun i => meet (Γ i) (Δ i),fun i => (hρ i).meet (m i) (n i),
    d.basis (fun _ => .left _ _),e.basis (fun _ => .right _ _)⟩

theorem filter (hρ : ∀ i, IsFilter R (ρ i)) (t) : IsFilter R (inEnv R ρ t) := by
  constructor
  · exact ⟨emptyBasis,fun i => (hρ i).all,.top⟩
  · intro a b l r
    obtain ⟨Γ,m,d,e⟩ := compatible hρ l r
    exact ⟨Γ,m,.pair d e⟩
  · rintro a b ⟨Γ,m,d⟩ le
    exact ⟨Γ,m,.weaken d le⟩

theorem variable_law (hρ : ∀ i, IsFilter R (ρ i)) (i c) :
    inEnv R ρ (var i) c ↔ ρ i c := by
  constructor
  · rintro ⟨Γ,m,d⟩
    exact (hρ i).up (m i) (var_inv d)
  · intro h
    let Γ : Basis A := fun j => if j = i then c else top
    refine ⟨Γ,?_,?_⟩
    · intro j
      unfold Γ
      split
      · subst j; exact h
      · exact (hρ j).all
    · have e : Γ i = c := if_pos rfl
      exact e ▸ (Has.var (Γ := Γ) (R := R) i)

theorem application (hρ : ∀ i, IsFilter R (ρ i)) (t u b) :
    inEnv R ρ (app t u) b ↔ applyFilter (inEnv R ρ t) (inEnv R ρ u) b := by
  constructor
  · rintro ⟨Γ,m,d⟩
    obtain ⟨a,f,x⟩ := application_generation d
    exact ⟨a,⟨Γ,m,f⟩,Γ,m,x⟩
  · rintro ⟨a,f,x⟩
    obtain ⟨Γ,m,d,e⟩ := compatible hρ f x
    exact ⟨Γ,m,.elim d e⟩

theorem abstraction (hρ : ∀ i, IsFilter R (ρ i)) (t c) :
    inEnv R ρ (lam t) c ↔ Gen R (fun d => ∃ a b,
      d = arr a b ∧ inEnv R (extendEnv (principal R a) ρ) t b) c := by
  constructor
  · rintro ⟨Γ,m,d⟩
    have h := d.denote
    change Gen R (fun e => ∃ a b, e = arr a b ∧ denote R t (push a Γ) b) c at h
    clear d
    induction h with
    | all => exact .all
    | seed z =>
      obtain ⟨a,b,rfl,k⟩ := z
      refine .seed ⟨a,b,rfl,push a Γ,?_,denote_has k⟩
      intro i
      cases i with
      | zero => exact Below.refl a
      | succ j => exact m j
    | meet _ _ l r => exact .meet l r
    | up _ le l => exact .up l le
  · intro h
    induction h with
    | all => exact (filter hρ _).all
    | seed z =>
      obtain ⟨a,b,rfl,Γ,m,k⟩ := z
      refine ⟨fun i => Γ (i+1),fun i => m (i+1),.intro (k.basis ?_)⟩
      intro i
      cases i with
      | zero => exact m 0
      | succ => exact .refl _
    | meet _ _ l r => exact (filter hρ _).meet l r
    | up _ le l => exact (filter hρ _).up l le

/-- Application of an abstraction to any filter, even one with no closed name. -/
theorem action {w} (v : Valid w R) (t) (X : Ty A → Prop) (b) :
    applyFilter (inEnv R ρ (lam t)) X b ↔ inEnv R (extendEnv X ρ) t b := by
  constructor
  · rintro ⟨a,⟨Γ,m,d⟩,h⟩
    refine ⟨push a Γ,?_,lam_inv v d⟩
    intro i
    cases i with
    | zero => exact h
    | succ j => exact m j
  · rintro ⟨Γ,m,d⟩
    refine ⟨Γ 0,⟨fun i => Γ (i+1),fun i => m (i+1),.intro (d.basis ?_)⟩,m 0⟩
    intro i
    cases i <;> exact .refl _

end Easy19.FilterLaws
