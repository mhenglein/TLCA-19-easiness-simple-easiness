import Easy19.Sequence

namespace Easy19.FilterTheory

open Easy19 Ty Tm

def eqn {A : Type} (R : Rules A) (s t : Tm) :=
  ∀ (Γ : Basis A) c, Has R Γ s c ↔ Has R Γ t c

theorem Has.rename {A : Type} {R : Rules A} {Γ Δ : Basis A} {t : Tm} {c : Ty A}
    (h : Has R Γ t c) (r : Nat → Nat)
    (le : ∀ i, Below R (Δ (r i)) (Γ i)) :
    Has R Δ (ren r t) c := by
  induction h generalizing Δ r with
  | var i => exact .weaken (.var (r i)) (le i)
  | top => exact .top
  | intro h ih =>
    apply Has.intro
    apply ih
    intro i
    cases i with
    | zero => exact .refl _
    | succ i => exact le i
  | elim h k ih hk => exact .elim (ih r le) (hk r le)
  | pair h k ih hk => exact .pair (ih r le) (hk r le)
  | weaken h sub ih => exact .weaken (ih r le) sub

theorem ren_congr {r s : Nat → Nat} (e : ∀ i, r i = s i) (t : Tm) :
    ren r t = ren s t := by
  induction t generalizing r s with
  | var i => exact congrArg Tm.var (e i)
  | app t u ihT ihU => exact appEq (ihT e) (ihU e)
  | lam t ih =>
    apply congrArg Tm.lam
    apply ih
    intro i
    cases i with
    | zero => rfl
    | succ i => exact congrArg Nat.succ (e i)

theorem Has.ren_succ {A : Type} {R : Rules A} {Γ : Basis A} {t : Tm} {c a : Ty A}
    (h : Has R Γ t c) : Has R (push a Γ) (ren Nat.succ t) c := by
  apply Easy19.FilterTheory.Has.rename h Nat.succ
  intro i
  exact .refl _

def shiftAt : Nat → Nat → Nat
  | 0, i => i + 1
  | _n + 1, 0 => 0
  | n + 1, i + 1 => shiftAt n i + 1

def dropAt : Nat → Nat → Nat
  | 0, 0 => 0
  | 0, i + 1 => i
  | _n + 1, 0 => 0
  | n + 1, i + 1 => dropAt n i + 1

def insertAt {A : Type} : Nat → Ty A → Basis A → Basis A
  | 0, a, Γ => push a Γ
  | n + 1, a, Γ => push (Γ 0) (insertAt n a (fun i => Γ (i + 1)))

theorem insertAt_shiftAt {A : Type} (n : Nat) (a : Ty A) (Γ : Basis A) (i : Nat) :
    insertAt n a Γ (shiftAt n i) = Γ i := by
  induction n generalizing i Γ with
  | zero => rfl
  | succ n ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih (fun j => Γ (j + 1)) i

theorem dropAt_shiftAt (n i : Nat) : dropAt n (shiftAt n i) = i := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    cases i with
    | zero => rfl
    | succ i => exact congrArg Nat.succ (ih i)

theorem shiftAt_ne (n i : Nat) : shiftAt n i ≠ n := by
  induction n generalizing i with
  | zero =>
    intro e
    cases e
  | succ n ih =>
    cases i with
    | zero =>
      intro e
      cases e
    | succ i =>
      intro e
      exact ih i (Nat.succ.inj e)

theorem shiftAt_up (n i : Nat) : upR (shiftAt n) i = shiftAt (n + 1) i := by
  cases n with
  | zero => cases i <;> rfl
  | succ n =>
    cases i with
    | zero => rfl
    | succ i => rfl

inductive Avoid : Nat → Tm → Prop where
  | var {n i} : i ≠ n → Avoid n (.var i)
  | app {n t u} : Avoid n t → Avoid n u → Avoid n (.app t u)
  | lam {n t} : Avoid (n + 1) t → Avoid n (.lam t)

theorem avoid_shiftAt (n : Nat) (t : Tm) : Avoid n (ren (shiftAt n) t) := by
  induction t generalizing n with
  | var i =>
    cases n with
    | zero =>
      change Avoid 0 (var (i + 1))
      apply Avoid.var
      intro e
      cases e
    | succ n =>
      cases i with
      | zero =>
        change Avoid (n + 1) (var 0)
        apply Avoid.var
        intro e
        cases e
      | succ i =>
        change Avoid (n + 1) (var (shiftAt (n + 1) (i + 1)))
        apply Avoid.var
        exact fun e => shiftAt_ne n i (Nat.succ.inj e)
  | app t u ihT ihU => exact .app (ihT n) (ihU n)
  | lam t ih =>
    change Avoid n (lam (ren (upR (shiftAt n)) t))
    apply Avoid.lam
    rw [ren_congr (shiftAt_up n)]
    exact ih (n + 1)

theorem insertAt_ne {A : Type} (n : Nat) (a b : Ty A) (Γ : Basis A) :
    ∀ i, i ≠ n → insertAt n a Γ i = insertAt n b Γ i := by
  induction n generalizing Γ with
  | zero =>
    intro i hi
    cases i with
    | zero => exact False.elim (hi rfl)
    | succ i => rfl
  | succ n ih =>
    intro i hi
    cases i with
    | zero => rfl
    | succ i =>
      apply ih (Γ := fun j => Γ (j + 1)) i
      intro e
      exact hi (congrArg Nat.succ e)

theorem Has.avoid_locality {A : Type} {R : Rules A} {Γ Δ : Basis A} {t : Tm} {c : Ty A}
    (h : Has R Γ t c) (avoid : Avoid n t)
    (same : ∀ i, i ≠ n → Γ i = Δ i) : Has R Δ t c := by
  induction h generalizing n Δ with
  | var i =>
    cases avoid with
    | var hne => exact same i hne ▸ .var i
  | top => exact .top
  | intro h ih =>
    cases avoid with
    | lam avoid =>
      apply Has.intro
      apply ih (n := n + 1)
      · exact avoid
      · intro i hi
        cases i with
        | zero => rfl
        | succ i => exact same i (fun e => hi (congrArg Nat.succ e))
  | elim h k ih hk =>
    cases avoid with
    | app avoidT avoidU => exact .elim (ih avoidT same) (hk avoidU same)
  | pair h k ih hk => exact .pair (ih avoid same) (hk avoid same)
  | weaken h sub ih => exact .weaken (ih avoid same) sub

theorem insertAt_top_drop_le {A : Type} {R : Rules A} (n : Nat) (Γ : Basis A) (i : Nat) :
    Below R (Γ (dropAt n i)) (insertAt n top Γ i) := by
  induction n generalizing i Γ with
  | zero =>
    cases i with
    | zero => exact .all _
    | succ i => exact .refl _
  | succ n ih =>
    cases i with
    | zero => exact .refl _
    | succ i =>
      exact ih (fun j => Γ (j + 1)) i

theorem ren_id (t : Tm) : ren (fun i => i) t = t := by
  induction t with
  | var i => rfl
  | app t u ihT ihU => exact appEq ihT ihU
  | lam t ih =>
    apply congrArg Tm.lam
    exact (ren_congr (fun i => by cases i <;> rfl) t).trans ih

theorem drop_shift_ren (n : Nat) (t : Tm) :
    ren (dropAt n) (ren (shiftAt n) t) = t := by
  rw [rr t (fun i => dropAt_shiftAt n i), ren_id]

theorem Has.unshift {A : Type} {R : Rules A} {Γ : Basis A} {t : Tm} {c a : Ty A}
    (h : Has R (insertAt n a Γ) (ren (shiftAt n) t) c) : Has R Γ t c := by
  have same : ∀ i, i ≠ n → insertAt n a Γ i = insertAt n top Γ i :=
    insertAt_ne n a top Γ
  have ht : Has R (insertAt n top Γ) (ren (shiftAt n) t) c :=
    Easy19.FilterTheory.Has.avoid_locality h (avoid_shiftAt n t)
      same
  have hr := Easy19.FilterTheory.Has.rename ht (dropAt n)
    (insertAt_top_drop_le n Γ)
  rw [drop_shift_ren n t] at hr
  exact hr

theorem substitute {A : Type} {R : Rules A} {Γ Δ : Basis A} {σ : Nat → Tm}
    {t : Tm} {c : Ty A} (h : Has R Δ t c)
    (hs : ∀ i, Has R Γ (σ i) (Δ i)) : Has R Γ (sub σ t) c := by
  induction h generalizing Γ σ with
  | var i => exact hs i
  | top => exact .top
  | intro h ih =>
    apply Has.intro
    apply ih
    intro i
    cases i with
    | zero => exact .var _
    | succ i => exact Easy19.FilterTheory.Has.ren_succ (hs i)
  | elim h k ih hk => exact .elim (ih hs) (hk hs)
  | pair h k ih hk => exact .pair (ih hs) (hk hs)
  | weaken h sub ih => exact .weaken (ih hs) sub

def meetBasis {A : Type} (Γ Δ : Basis A) : Basis A :=
  fun i => meet (Γ i) (Δ i)

theorem meetBasis_left {A : Type} {R : Rules A} (Γ Δ : Basis A) (i : Nat) :
    Below R (meetBasis Γ Δ i) (Γ i) := .left _ _

theorem meetBasis_right {A : Type} {R : Rules A} (Γ Δ : Basis A) (i : Nat) :
    Below R (meetBasis Γ Δ i) (Δ i) := .right _ _

theorem lam_substitution_inv {A : Type} {R : Rules A}
    {Γ : Basis A} {σ : Nat → Tm} {t : Tm} {c : Ty A}
    (body : ∀ (Γ : Basis A) (σ : Nat → Tm) (c : Ty A),
      Has R Γ (sub σ t) c →
        ∃ Δ, (∀ i, Has R Γ (σ i) (Δ i)) ∧ Has R Δ t c)
    (h : Has R Γ (lam (sub (up σ) t)) c) :
    ∃ Δ, (∀ i, Has R Γ (σ i) (Δ i)) ∧ Has R Δ (lam t) c := by
  generalize he : Tm.lam (sub (up σ) t) = q at h
  induction h with
  | var => cases he
  | top =>
    refine ⟨fun _ => top, fun _ => .top, .top⟩
  | intro h ih =>
    cases he
    obtain ⟨Δ, hs, ht⟩ := body _ (up σ) _ h
    let Δ₀ : Basis A := fun i => Δ (i + 1)
    have d0 : Below R _ (Δ 0) := var_inv (hs 0)
    have ht' : Has R (push _ Δ₀) t _ := ht.basis (fun i => by
      cases i with
      | zero => exact d0
      | succ i => exact .refl _)
    refine ⟨Δ₀, ?_, .intro ht'⟩
    intro i
    have hi := hs (Nat.succ i)
    change Has R _ (ren Nat.succ (σ i)) _ at hi
    have hu := Easy19.FilterTheory.Has.unshift (n := 0) (a := _) hi
    change Has R _ (σ i) _ at hu
    exact hu
  | elim => cases he
  | pair h k ih ik =>
    obtain ⟨Δ, hs, ht⟩ := ih he
    obtain ⟨Ξ, hs', ht'⟩ := ik he
    refine ⟨meetBasis Δ Ξ, ?_, .pair ?_ ?_⟩
    · intro i; exact .pair (hs i) (hs' i)
    · exact ht.basis (meetBasis_left Δ Ξ)
    · exact ht'.basis (meetBasis_right Δ Ξ)
  | weaken h sub ih =>
    obtain ⟨Δ, hs, ht⟩ := ih he
    exact ⟨Δ, hs, .weaken ht sub⟩

theorem fundamental {A : Type} {R : Rules A}
    {Γ : Basis A} {σ : Nat → Tm} {t : Tm} {c : Ty A} :
    Has R Γ (sub σ t) c ↔
      ∃ Δ, (∀ i, Has R Γ (σ i) (Δ i)) ∧ Has R Δ t c := by
  induction t generalizing Γ σ c with
  | var i =>
    constructor
    · intro h
      change Has R Γ (σ i) c at h
      let Δ : Basis A := fun j => if j = i then c else top
      refine ⟨Δ, ?_, ?_⟩
      · intro j
        by_cases e : j = i
        · subst j
          change Has R Γ (σ i) (if i = i then c else top)
          rw [if_pos rfl]
          exact h
        · change Has R Γ (σ j) (if j = i then c else top)
          rw [if_neg e]
          exact .top
      · have deq : Δ i = c := by
          change (if i = i then c else top) = c
          exact if_pos rfl
        rw [← deq]
        exact .var i
    · rintro ⟨Δ, hs, h⟩
      change Has R Δ (var i) c at h
      exact .weaken (hs i) (var_inv h)
  | app t u ihT ihU =>
    constructor
    · intro h
      change Has R Γ (app (sub σ t) (sub σ u)) c at h
      obtain ⟨a, ht, hu⟩ := application_generation h
      obtain ⟨Δ, hs, ht'⟩ := ihT.mp ht
      obtain ⟨Ξ, hs', hu'⟩ := ihU.mp hu
      let Θ := meetBasis Δ Ξ
      refine ⟨Θ, ?_, ?_⟩
      · intro i
        exact .pair (hs i) (hs' i)
      · exact .elim (ht'.basis (meetBasis_left Δ Ξ))
          (hu'.basis (meetBasis_right Δ Ξ))
    · rintro ⟨Δ, hs, h⟩
      exact substitute h hs
  | lam t ih =>
    constructor
    · intro h
      exact lam_substitution_inv
        (fun Γ σ c h => (ih (Γ := Γ) (σ := σ) (c := c)).mp h) h
    · rintro ⟨Δ, hs, h⟩
      exact substitute h hs

theorem lam_congr {A : Type} {R : Rules A} {p q : Tm}
    (e : eqn R p q) {Γ : Basis A} {c : Ty A} :
    Has R Γ (lam p) c → Has R Γ (lam q) c := by
  intro h
  generalize he : Tm.lam p = s at h
  induction h with
  | var => cases he
  | top => exact .top
  | intro h ih =>
    cases he
    exact .intro ((e _ _).mp h)
  | elim => cases he
  | pair h k ih hk =>
    exact .pair (ih he) (hk he)
  | weaken h sub ih => exact .weaken (ih he) sub

theorem beta_cong {A : Type} {R : Rules A} {w : Version} (v : Valid w R) :
    BetaCong (eqn R) := by
  constructor
  · intro t Γ c
    exact Iff.rfl
  · intro t u e Γ c
    exact (e Γ c).symm
  · intro t u z e f Γ c
    exact (e Γ c).trans (f Γ c)
  · intro t u v x e f Γ c
    constructor
    · intro h
      obtain ⟨a, ht, hu⟩ := application_generation h
      exact .elim ((e Γ (arr a c)).mp ht) ((f Γ a).mp hu)
    · intro h
      obtain ⟨a, ht, hu⟩ := application_generation h
      exact .elim ((e Γ (arr a c)).mpr ht) ((f Γ a).mpr hu)
  · intro t u e Γ c
    have es : eqn R u t := fun Γ c => (e Γ c).symm
    exact ⟨lam_congr e, lam_congr es⟩
  · intro t u Γ c
    constructor
    · intro h
      obtain ⟨a, hf, hu⟩ := application_generation h
      have body : Has R (push a Γ) t c := lam_inv v hf
      have hs : ∀ i, Has R Γ (single u i) ((push a Γ) i) := by
        intro i
        cases i with
        | zero => exact hu
        | succ i => exact .var i
      change Has R Γ (sub (single u) t) c
      exact substitute body hs
    · intro h
      have hsub : Has R Γ (sub (single u) t) c := by
        change Has R Γ (sub (single u) t) c at h
        exact h
      obtain ⟨Δ, hs, body⟩ := (fundamental (R := R)).mp hsub
      have hu : Has R Γ u (Δ 0) := by
        have hi := hs 0
        change Has R Γ u (Δ 0) at hi
        exact hi
      have body' : Has R (push (Δ 0) Γ) t c := body.basis (fun i => by
        cases i with
        | zero => exact .refl _
        | succ i =>
          change Below R (Γ i) (Δ (Nat.succ i))
          have hi := hs (Nat.succ i)
          change Has R Γ (var i) (Δ (Nat.succ i)) at hi
          exact var_inv hi)
      exact .elim (.intro body') hu

theorem stable {A : Type} {R : Rules A} {w : Version} (_v : Valid w R) :
    Stable (eqn R) := by
  intro s t h σ Γ c
  constructor
  · intro hs
    obtain ⟨Δ, hσ, ht⟩ := (fundamental (R := R)).mp hs
    obtain ht' := (h Δ c).mp ht
    exact (fundamental (R := R)).mpr ⟨Δ, hσ, ht'⟩
  · intro ht
    obtain ⟨Δ, hσ, hs⟩ := (fundamental (R := R)).mp ht
    obtain hs' := (h Δ c).mpr hs
    exact (fundamental (R := R)).mpr ⟨Δ, hσ, hs'⟩

theorem proper {A : Type} {R : Rules A} {w : Version} (v : Valid w R)
    {a : Ty A} (bad : ¬ Below R top a) : ¬ eqn R K F := by
  intro h
  have hk : Has R emptyBasis K (arr a (arr top a)) := .intro (.intro (.var 1))
  have hf := (h emptyBasis (arr a (arr top a))).mp hk
  have hbody := lam_inv v hf
  have hvar := lam_inv v hbody
  exact bad (var_inv hvar)

theorem inEnv_principal_iff {A : Type} {R : Rules A} {Γ : Basis A} {t : Tm} {c : Ty A} :
    inEnv R (fun i => principal R (Γ i)) t c ↔ Has R Γ t c := by
  constructor
  · rintro ⟨Δ, hΔ, ht⟩
    exact ht.basis hΔ
  · intro h
    exact ⟨Γ, fun i => .refl _, h⟩

theorem eqn.environment {A : Type} {R : Rules A} {s t : Tm} (h : eqn R s t)
    (ρ : Nat → Ty A → Prop) (c) : inEnv R ρ s c ↔ inEnv R ρ t c := by
  constructor
  · rintro ⟨Γ, m, hs⟩
    exact ⟨Γ, m, (h Γ c).mp hs⟩
  · rintro ⟨Γ, m, ht⟩
    exact ⟨Γ, m, (h Γ c).mpr ht⟩

theorem eqn_iff_inEnv {A : Type} {R : Rules A} {s t : Tm} :
    eqn R s t ↔
      ∀ (ρ : Nat → Ty A → Prop), (∀ i, IsFilter R (ρ i)) →
        ∀ c, inEnv R ρ s c ↔ inEnv R ρ t c := by
  constructor
  · exact fun h ρ _ => h.environment ρ
  · intro h Γ c
    let ρ : Nat → Ty A → Prop := fun i => principal R (Γ i)
    have hf : ∀ i, IsFilter R (ρ i) := by
      intro i
      exact principal_filter R (Γ i)
    have he := h ρ hf c
    have hp := inEnv_principal_iff (R := R) (Γ := Γ) (t := s) (c := c)
    have hq := inEnv_principal_iff (R := R) (Γ := Γ) (t := t) (c := c)
    constructor
    · intro hs
      exact hq.mp (he.mp (hp.mpr hs))
    · intro ht
      exact hp.mp (he.mpr (hq.mpr ht))

end Easy19.FilterTheory
