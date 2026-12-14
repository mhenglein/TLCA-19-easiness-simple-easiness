import Easy19.Separation

/- Term denotations by filter application and abstraction, on principal
   environments. Also compare with arbitrary environments in AL, Def. 2.2. -/
namespace Easy19
open Ty
variable {A : Type} {R : Rules A}

structure IsFilter (R : Rules A) (X : Ty A → Prop) : Prop where
  all : X top
  meet : ∀ {a b}, X a → X b → X (.meet a b)
  up : ∀ {a b}, X a → Below R a b → X b

def principal (R : Rules A) (a : Ty A) := Below R a

theorem principal_filter (R : Rules A) (a) : IsFilter R (principal R a) :=
  ⟨.all _, fun h k => .trans (.idem _) (.mono h k), fun h l => .trans h l⟩

theorem type_filter (R : Rules A) (Γ t) : IsFilter R (Has R Γ t) :=
  ⟨.top, Has.pair, Has.weaken⟩

def applyFilter (X Y : Ty A → Prop) (b : Ty A) :=
  ∃ a, X (arr a b) ∧ Y a

theorem apply_filter {X Y : Ty A → Prop} (l : IsFilter R X) (r : IsFilter R Y) :
    IsFilter R (applyFilter X Y) := by
  constructor
  · exact ⟨top, l.up l.all .eta, r.all⟩
  · rintro b c ⟨a, f, x⟩ ⟨e, g, y⟩
    exact ⟨meet a e, l.up (l.meet (l.up f (.arrow (.left _ _) (.refl _)))
      (l.up g (.arrow (.right _ _) (.refl _)))) (.dist _ _ _), r.meet x y⟩
  · rintro b c ⟨a, f, x⟩ le
    exact ⟨a, l.up f (.arrow (.refl _) le), x⟩

/-- Closure under top, binary meets and upward movement. -/
inductive Gen (R : Rules A) (X : Ty A → Prop) : Ty A → Prop where
  | all : Gen R X .top
  | seed {c} : X c → Gen R X c
  | meet {a b} : Gen R X a → Gen R X b → Gen R X (.meet a b)
  | up {a b} : Gen R X a → Below R a b → Gen R X b

theorem gen_filter (R : Rules A) (X) : IsFilter R (Gen R X) :=
  ⟨.all, Gen.meet, Gen.up⟩

/-- The least filter containing the specified generators. -/
theorem Gen.into {W X : Ty A → Prop} {c} (d : Gen R W c)
    (f : IsFilter R X) (seed : ∀ b, W b → X b) : X c := by
  induction d with
  | all => exact f.all
  | seed h => exact seed _ h
  | meet _ _ l k => exact f.meet l k
  | up _ le l => exact f.up l le

/-- At a lambda, evaluate the body at each compact argument ↑a, then
    generate a filter from the corresponding arrows. -/
def denote (R : Rules A) : Tm → Basis A → Ty A → Prop
  | .var i, Γ => principal R (Γ i)
  | .app t u, Γ => applyFilter (denote R t Γ) (denote R u Γ)
  | .lam t, Γ => Gen R (fun c => ∃ a b, c = arr a b ∧ denote R t (push a Γ) b)

theorem denotes_filter (R : Rules A) (t Γ) : IsFilter R (denote R t Γ) := by
  induction t with
  | var => exact principal_filter _ _
  | app _ _ h k => exact apply_filter h k
  | lam => exact gen_filter _ _

theorem Has.denote {Γ t c} (h : Has R Γ t c) : Easy19.denote R t Γ c := by
  induction h with
  | var => exact Below.refl _
  | top => exact (denotes_filter _ _ _).all
  | intro _ ih => exact Gen.seed ⟨_, _, rfl, ih⟩
  | elim _ _ h k => exact ⟨_, h, k⟩
  | pair _ _ h k => exact (denotes_filter _ _ _).meet h k
  | weaken _ le h => exact (denotes_filter _ _ _).up h le

theorem denote_has {t Γ c} (h : denote R t Γ c) : Has R Γ t c := by
  induction t generalizing Γ c with
  | var i => exact .weaken (.var i) h
  | app t u ht hu =>
    obtain ⟨_, f, x⟩ := h
    exact .elim (ht f) (hu x)
  | lam t ht =>
    change Gen R (fun e => ∃ a b, e = arr a b ∧ denote R t (push a Γ) b) c at h
    induction h with
    | all => exact .top
    | seed h =>
      obtain ⟨a,b,rfl,k⟩ := h
      exact .intro (ht k)
    | meet _ _ l r => exact .pair l r
    | up _ le l => exact .weaken l le

theorem interpretation {t Γ c} : denote R t Γ c ↔ Has R Γ t c := ⟨denote_has, Has.denote⟩

theorem Has.basis {Γ Δ t c} (h : Has R Γ t c) (le : ∀ i, Below R (Δ i) (Γ i)) :
    Has R Δ t c := by
  induction h generalizing Δ with
  | var i => exact .weaken (.var i) (le i)
  | top => exact .top
  | intro _ ih =>
    apply Has.intro
    apply ih
    intro i
    cases i with
    | zero => exact .refl _
    | succ i => exact le i
  | elim _ _ l r => exact .elim (l le) (r le)
  | pair _ _ l r => exact .pair (l le) (r le)
  | weaken _ sub ih => exact .weaken (ih le) sub

theorem Has.locality {Γ t c n} (h : Has R Γ t c) (sc : Scoped n t)
    (Δ : Basis A) (eq : ∀ i, i < n → Γ i = Δ i) : Has R Δ t c := by
  induction h generalizing n Δ with
  | var i => rw [eq i sc]; exact .var _
  | top => exact .top
  | intro _ ih =>
    apply Has.intro
    apply ih (n := n+1) sc
    intro i hi
    cases i with
    | zero => rfl
    | succ i => exact eq i (Nat.lt_of_succ_lt_succ hi)
  | elim _ _ l r => exact .elim (l sc.1 Δ eq) (r sc.2 Δ eq)
  | pair _ _ l r => exact .pair (l sc Δ eq) (r sc Δ eq)
  | weaken _ sub ih => exact .weaken (ih sc Δ eq) sub

theorem Has.closed_basis {Γ t c} (h : Has R Γ t c) (hc : Closed t) (Δ : Basis A) :
    Has R Δ t c :=
  h.locality hc Δ (fun i hi => False.elim (Nat.not_lt_zero i hi))

def inEnv (R : Rules A) (ρ : Nat → Ty A → Prop) (t : Tm) (c : Ty A) :=
  ∃ Γ : Basis A, (∀ i, ρ i (Γ i)) ∧ Has R Γ t c

theorem closed_env {ρ t c} (hρ : ∀ i, IsFilter R (ρ i)) (hc : Closed t) :
    inEnv R ρ t c ↔ denote R t emptyBasis c := by
  constructor
  · rintro ⟨Γ, _, h⟩
    exact (h.locality hc emptyBasis (fun i hi => False.elim (Nat.not_lt_zero i hi))).denote
  · intro h
    exact ⟨emptyBasis, fun i => (hρ i).all, denote_has h⟩

def semanticExact {B} (t : Tm) (R : Rules A) (S : Rules B) (i : A → B) (z : Ty A) :=
  ∀ b : Ty B, denote S t emptyBasis b ↔
    ∃ c : Ty A, denote R t emptyBasis c ∧ Below S (meet (c.map i) (z.map i)) b

theorem exact_iff {B t} {S : Rules B} {i : A → B} {z} :
    semanticExact t R S i z ↔ ExactTypes t R S i z := by
  constructor
  · intro h b
    constructor
    · intro k
      obtain ⟨c, hc, le⟩ := (h b).mp k.denote
      exact ⟨c, denote_has hc, le⟩
    · rintro ⟨c, hc, le⟩
      exact denote_has ((h b).mpr ⟨c, hc.denote, le⟩)
  · intro h b
    constructor
    · intro k
      obtain ⟨c, hc, le⟩ := (h b).mp (denote_has k)
      exact ⟨c, hc.denote, le⟩
    · rintro ⟨c, hc, le⟩
      exact ((h b).mpr ⟨c, denote_has hc, le⟩).denote

def FilterSimple (v : Version) (t : Tm) :=
  Closed t ∧ Unsolvable t ∧ ∀ (T : EITT v) z, ∃ (U : EITT v) (i : T.Name → U.Name),
    Conservative T.rules U.rules i ∧ semanticExact t T.rules U.rules i z

theorem filter_iff {v t} : FilterSimple v t ↔ Pointwise v t := by
  constructor
  · rintro ⟨c,u,h⟩
    refine ⟨c,u,?_⟩
    intro T z
    obtain ⟨U,i,k,e⟩ := h T z
    exact ⟨U,i,k,exact_iff.mp e⟩
  · rintro ⟨c,u,h⟩
    refine ⟨c,u,?_⟩
    intro T z
    obtain ⟨U,i,k,e⟩ := h T z
    exact ⟨U,i,k,exact_iff.mpr e⟩

theorem semantic_separation (v : Version) : Easy M ∧ ¬ FilterSimple v M :=
  ⟨M_easy, fun h => no_pointwise v (filter_iff.mp h)⟩

end Easy19
