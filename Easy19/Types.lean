import Easy19.Syntax

/- Alessi and Lusin, sections 1 and 3. Non-top atoms have names of type A.
   An injection implements literal inclusion up to a renaming of fresh atoms. -/
namespace Easy19

inductive Ty (A : Type) where
  | top
  | atom : A → Ty A
  | meet : Ty A → Ty A → Ty A
  | arr : Ty A → Ty A → Ty A

open Ty
variable {A B : Type}

def Ty.map (i : A → B) : Ty A → Ty B
  | top => top
  | atom c => atom (i c)
  | meet a b => meet (a.map i) (b.map i)
  | arr a b => arr (a.map i) (b.map i)

def constTy : Option A → Ty A
  | none => top
  | some c => atom c

abbrev Branch (A : Type) := Option A × Ty A

def arrows : List (Branch A) → Ty A
  | [] => top
  | [(c,b)] => arr (constTy c) b
  | (c,b) :: d :: ds => meet (arr (constTy c) b) (arrows (d :: ds))

structure Rules (A : Type) where
  expand : A → List (Branch A)
  edge : A → A → Prop

/-- Exactly the generated preorder. No conversion or extra closure axiom. -/
inductive Below (R : Rules A) : Ty A → Ty A → Prop where
  | refl (a) : Below R a a
  | trans {a b c} : Below R a b → Below R b c → Below R a c
  | idem (a) : Below R a (meet a a)
  | left (a b) : Below R (meet a b) a
  | right (a b) : Below R (meet a b) b
  | mono {a b c d} : Below R a c → Below R b d → Below R (meet a b) (meet c d)
  | all (a) : Below R a top
  | eta : Below R top (arr top top)
  | dist (a b c) : Below R (meet (arr a b) (arr a c)) (arr a (meet b c))
  | arrow {a b c d} : Below R c a → Below R b d → Below R (arr a b) (arr c d)
  | atomLe {c d} : R.edge c d → Below R (atom c) (atom d)
  | unfoldAt (c) : Below R (atom c) (arrows (R.expand c))
  | foldAt (c) : Below R (arrows (R.expand c)) (atom c)

def onAtom (p : A → Prop) : Ty A → Prop
  | atom a => p a
  | top | meet _ _ | arr _ _ => False

/-- The atomic comparison in the extra axiom list, before closing under rules. -/
def Primitive (R : Rules A) (c e : Ty A) : Prop :=
  onAtom (fun i => onAtom (R.edge i) e) c

def Compatible (R : Rules A) (test : Ty A → Ty A → Prop) : Prop :=
  ∀ a b, R.edge a b ↔ ∀ q, q ∈ R.expand b →
    ∃ p, p ∈ R.expand a ∧ test (constTy q.1) (constTy p.1) ∧ test p.2 q.2

/-- Two readings of the atomic side condition, both checked below. -/
inductive Version where
  | primitive
  | derived

def Valid (v : Version) (R : Rules A) : Prop :=
  match v with
  | .primitive => (∀ a, R.expand a ≠ []) ∧ Compatible R (Primitive R)
  | .derived => (∀ a, R.expand a ≠ []) ∧ Compatible R (Below R)

structure EITT (v : Version) where
  Name : Type
  countable : ∃ code : Name → Nat, ∀ a b, code a = code b → a = b
  rules : Rules Name
  valid : Valid v rules

abbrev Basis (A : Type) := Nat → Ty A
def emptyBasis : Basis A := fun _ => top
def push (a : Ty A) (Γ : Basis A) : Basis A
  | 0 => a
  | i+1 => Γ i

/-- Free variables absent from a basis can always receive top. -/
inductive Has (R : Rules A) : Basis A → Tm → Ty A → Prop where
  | var {Γ} (i) : Has R Γ (.var i) (Γ i)
  | top {Γ t} : Has R Γ t .top
  | intro {Γ t a b} : Has R (push a Γ) t b → Has R Γ (.lam t) (.arr a b)
  | elim {Γ t u a b} : Has R Γ t (.arr a b) → Has R Γ u a → Has R Γ (.app t u) b
  | pair {Γ t a b} : Has R Γ t a → Has R Γ t b → Has R Γ t (.meet a b)
  | weaken {Γ t a b} : Has R Γ t a → Below R a b → Has R Γ t b

/-- Transport any derivation along a map preserving the order on old types.
    Neither injectivity nor order reflection is needed here. -/
theorem Has.transport {R : Rules A} {S : Rules B} {f : A → B}
    (le : ∀ a b, Below R a b → Below S (a.map f) (b.map f))
    {Γ Δ t c} (d : Has R Γ t c) (e : ∀ i, Δ i = (Γ i).map f) :
    Has S Δ t (c.map f) := by
  induction d generalizing Δ with
  | var i => rw [← e i]; exact .var _
  | top => exact .top
  | intro _ k =>
    refine .intro (k ?_)
    intro i
    cases i with
    | zero => rfl
    | succ i => exact e i
  | elim _ _ l k => exact .elim (l e) (k e)
  | pair _ _ l k => exact .pair (l e) (k e)
  | weaken _ sub k => exact .weaken (k e) (le _ _ sub)

theorem application_generation {R : Rules A} {Γ : Basis A} {t u : Tm} {b}
    (h : Has R Γ (.app t u) b) :
    ∃ a, Has R Γ t (arr a b) ∧ Has R Γ u a := by
  generalize he : Tm.app t u = s at h
  induction h with
  | var => cases he
  | top => exact ⟨top, .weaken .top .eta, .top⟩
  | intro => cases he
  | elim f x => cases he; exact ⟨_, f, x⟩
  | pair _ _ ih ik =>
    obtain ⟨a, f, x⟩ := ih he
    obtain ⟨c, g, y⟩ := ik he
    exact ⟨meet a c, .weaken
      (.pair (.weaken f (.arrow (.left _ _) (.refl _)))
        (.weaken g (.arrow (.right _ _) (.refl _)))) (.dist _ _ _), .pair x y⟩
  | weaken _ sub ih =>
    obtain ⟨a, f, x⟩ := ih he
    exact ⟨a, .weaken f (.arrow (.refl _) sub), x⟩

def Conservative (R : Rules A) (S : Rules B) (i : A → B) :=
  (∀ a b, i a = i b → a = b) ∧
  ∀ a b, Below R a b ↔ Below S (a.map i) (b.map i)

/-- The biconditional ranges over the *whole* extended type language. -/
def ExactTypes (t : Tm) (R : Rules A) (S : Rules B) (i : A → B) (z : Ty A) :=
  ∀ b : Ty B, Has S emptyBasis t b ↔
    ∃ c : Ty A, Has R emptyBasis t c ∧ Below S (meet (c.map i) (z.map i)) b

def CanExtend {v} (T : EITT v) (t : Tm) (z : Ty T.Name) :=
  ∃ (U : EITT v) (i : T.Name → U.Name),
    Conservative T.rules U.rules i ∧ ExactTypes t T.rules U.rules i z

/-- Pointwise version of Carraro and Salibra, Definition 3.8, via type assignment. -/
def Pointwise (v : Version) (t : Tm) :=
  Closed t ∧ Unsolvable t ∧ ∀ (T : EITT v) z, CanExtend T t z

/-- Alessi and Lusin, Definition 3.3. A single scheme supplies all extensions. -/
def ByScheme (v : Version) (t : Tm) :=
  Closed t ∧ Unsolvable t ∧
  ∃ (out : (T : EITT v) → Ty T.Name → EITT v)
    (inc : (T : EITT v) → (z : Ty T.Name) → T.Name → (out T z).Name),
    ∀ T z, Conservative T.rules (out T z).rules (inc T z) ∧
      ExactTypes t T.rules (out T z).rules (inc T z) z

/-- Literal extra-axiom test of ADL (2004), Definition 2(5). -/
def SimpleEasy := ByScheme .primitive
def SimpleEasyCS := Pointwise .derived

theorem scheme_pointwise {v t} (h : ByScheme v t) : Pointwise v t := by
  obtain ⟨c, u, out, inc, valid⟩ := h
  exact ⟨c, u, fun T z => ⟨out T z, inc T z, valid T z⟩⟩

/-- Exactness must explain each forced old consequence in the starting theory. -/
theorem CanExtend.explain {v} {T : EITT v} {t : Tm} {z b : Ty T.Name}
    (ex : CanExtend T t z)
    (force : ∀ (U : EITT v) (i : T.Name → U.Name), Conservative T.rules U.rules i →
      Has U.rules emptyBasis t (z.map i) → Has U.rules emptyBasis t (b.map i)) :
    ∃ c, Has T.rules emptyBasis t c ∧ Below T.rules (meet c z) b := by
  obtain ⟨U,i,cons,h⟩ := ex
  have hz := (h (z.map i)).mpr ⟨top,.top,.right _ _⟩
  obtain ⟨c,hc,le⟩ := (h _).mp (force U i cons hz)
  exact ⟨c,hc,(cons.2 (meet c z) b).mpr le⟩

/-- One forced old consequence absent from the proposed old generator suffices. -/
theorem obstruction {v t} (T : EITT v) (a b : Ty T.Name)
    (force : ∀ (U : EITT v) (i : T.Name → U.Name), Conservative T.rules U.rules i →
      Has U.rules emptyBasis t (a.map i) → Has U.rules emptyBasis t (b.map i))
    (missing : ∀ c, Has T.rules emptyBasis t c → Below T.rules (meet c a) b → False) :
    ¬ CanExtend T t a := by
  intro ex
  obtain ⟨c,hc,le⟩ := ex.explain force
  exact missing c hc le

end Easy19
