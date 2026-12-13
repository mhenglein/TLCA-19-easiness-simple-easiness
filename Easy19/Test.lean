import Easy19.Types
import Easy19.Fixed

/- One non-top atom, one expansion. The finite table interprets only the
   indicated term evaluations. There is no total lambda-model assumption. -/
namespace Easy19.Test
open Ty

def a : Ty Unit := atom ()
def b : Ty Unit := arr top a
/-- A one-atom presentation a ~ a → c. -/
def branch (c : Ty Unit) : Branch Unit := (some (), c)
def singleRules (v : Version) (c : Ty Unit) : Rules Unit where
  expand _ := [branch c]
  edge _ _ := match v with
    | .primitive => False
    | .derived => True

theorem singleValid (v : Version) (c : Ty Unit) : Valid v (singleRules v c) := by
  cases v with
  | primitive =>
    refine ⟨(by intros _ h; cases h), ?_⟩
    intro i j
    constructor
    · intro h; exact False.elim h
    · intro h
      obtain ⟨p, hp, l, _⟩ := h (branch c) (.head _)
      change p ∈ [branch c] at hp
      cases hp with
      | head => exact l
      | tail _ h => cases h
  | derived =>
    refine ⟨(by intros _ h; cases h), ?_⟩
    intro i j
    constructor
    · intro _ q hq
      exact ⟨q, hq, .refl _, .refl _⟩
    · intro _; exact True.intro

def singleTheory (v : Version) (c : Ty Unit) : EITT v where
  Name := Unit
  countable := ⟨fun _ => 0, fun _ _ _ => rfl⟩
  rules := singleRules v c
  valid := singleValid v c

def rules (v : Version) := singleRules v (arr a b)
def base (v : Version) := singleTheory v (arr a b)
theorem valid (v : Version) : Valid v (rules v) := singleValid v _

/-- The six rows appear in the order used in the paper. -/
inductive V where
  | d | o | f | m | v | z

open V

def row (cd co cf cm cv cz : V) : V → V
  | d => cd
  | o => co
  | f => cf
  | m => cm
  | v => cv
  | z => cz

def op : V → V → V
  | d => row o m m m d z
  | o => row v m m m m z
  | f => row m m m m v z
  | m => fun _ => m
  | v => fun _ => d
  | z => fun _ => z

theorem d_row (x) : op d x = op x x := by cases x <;> rfl
theorem f_row (x) : op f x = op o (op x x) := by cases x <;> rfl

def marked : V → Prop
  | d | z => True
  | o | f | m | v => False

def Sat : Ty Unit → V → Prop
  | .top, _ => True
  | .atom _, x => marked x
  | .meet c e, x => Sat c x ∧ Sat e x
  | .arr c e, x => ∀ y, Sat c y → Sat e (op x y)

theorem greatest (c : Ty Unit) : Sat c z := by
  induction c with
  | top | atom => exact True.intro
  | meet _ _ h k => exact ⟨h,k⟩
  | arr _ _ _ k => exact fun _ _ => k

theorem least (c : Ty Unit) : Sat c m → ∀ x, Sat c x := by
  induction c with
  | top => exact fun _ _ => True.intro
  | atom => exact fun h => False.elim h
  | meet _ _ h k => exact fun e x => ⟨h e.1 x, k e.2 x⟩
  | arr c _ _ k => exact fun e _ _ _ => k (e z (greatest c)) _

theorem expansion (x) : Sat a x ↔ Sat (arr a (arr a b)) x := by
  constructor
  · intro hx
    cases x with
    | z => exact greatest _
    | d =>
      intro y hy
      cases y with
      | z => exact greatest _
      | d =>
        intro w hw
        cases w with
        | z => exact greatest _
        | d => exact fun _ _ => True.intro
        | _ => exact False.elim hw
      | _ => exact False.elim hy
    | _ => exact False.elim hx
  · intro h
    have k := h d True.intro d True.intro d True.intro
    cases x with
    | d | z => exact True.intro
    | _ => exact False.elim k

theorem sound_below {w c e} (h : Below (rules w) c e) : ∀ x, Sat c x → Sat e x := by
  induction h with
  | refl => exact fun _ h => h
  | trans _ _ l r => exact fun x h => r x (l x h)
  | idem => exact fun _ h => ⟨h,h⟩
  | left => exact fun _ h => h.1
  | right => exact fun _ h => h.2
  | mono _ _ l r => exact fun x h => ⟨l x h.1, r x h.2⟩
  | all => exact fun _ _ => True.intro
  | eta => exact fun _ _ _ _ => True.intro
  | dist => exact fun _ h y hy => ⟨h.1 y hy, h.2 y hy⟩
  | arrow _ _ l r => exact fun _ h y hy => r _ (h y (l y hy))
  | atomLe => exact fun _ h => h
  | unfoldAt => exact fun x => (expansion x).mp
  | foldAt => exact fun x => (expansion x).mpr

def extend (ρ : Nat → V) (x : V) : Nat → V
  | 0 => x
  | i+1 => ρ i

/-- A partial evaluation certificate. The lambda clause checks every input. -/
inductive Eval : (Nat → V) → Tm → V → Prop where
  | var {ρ} (i) : Eval ρ (.var i) (ρ i)
  | app {ρ t u x y} : Eval ρ t x → Eval ρ u y → Eval ρ (.app t u) (op x y)
  | lam {ρ t x} : (∀ y, Eval (extend ρ y) t (op x y)) → Eval ρ (.lam t) x

theorem sound_has {w Γ t c} (h : Has (rules w) Γ t c) :
    ∀ {ρ x}, Eval ρ t x → (∀ i, Sat (Γ i) (ρ i)) → Sat c x := by
  induction h with
  | var i =>
    intro ρ x ev ok
    cases ev; exact ok i
  | top => exact fun _ _ => True.intro
  | intro _ ih =>
    intro ρ x ev ok
    cases ev with
    | lam body =>
      intro y hy
      apply ih (body y)
      intro i
      cases i with
      | zero => exact hy
      | succ i => exact ok i
  | elim _ _ l r =>
    intro ρ x ev ok
    cases ev with
    | app f a => exact l f ok _ (r a ok)
  | pair _ _ l r => exact fun ev ok => ⟨l ev ok, r ev ok⟩
  | weaken _ sub ih => exact fun ev ok => sound_below sub _ (ih ev ok)

theorem eval_delta (ρ) : Eval ρ delta d := by
  apply Eval.lam
  intro x
  rw [d_row]
  exact .app (.var 0) (.var 0)

theorem eval_D (ρ) : Eval ρ D f := by
  apply Eval.lam
  intro x
  rw [f_row]
  exact .app (.app (eval_delta _) (eval_delta _)) (.app (.var 0) (.var 0))

theorem eval_M (ρ) : Eval ρ M m := .app (eval_D ρ) (eval_D ρ)

/-- Every old type of M contains every value. The requested atom contains
    d, but b excludes it since applying d to d gives o. -/
theorem old_gap {w} (c) (h : Has (rules w) emptyBasis M c)
    (le : Below (rules w) (meet c a) b) : False := by
  have hc := sound_has h (eval_M (fun _ => z)) (fun _ => True.intro)
  have hb := sound_below le d ⟨least c hc d, True.intro⟩
  exact hb d True.intro

end Easy19.Test
