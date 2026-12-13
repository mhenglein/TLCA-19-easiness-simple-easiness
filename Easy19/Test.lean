import Easy19.Types
import Easy19.Fixed

/- One non-top atom, one expansion. The finite table interprets only the
   indicated typing bounds. There is no total lambda-model assumption. -/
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

/-- A finite certificate only needs rows for the two abstractions in the proof.
    The extreme values validate the shortcut for arbitrary input and the old gap. -/
structure Table (V : Type) where
  op : V → V → V
  marked : V → Prop
  z : V
  m : V
  z_row : ∀ y, op z y = z
  m_row : ∀ y, op m y = m
  yes : marked z
  no : ¬ marked m

variable {W : Type}

def Sat (T : Table W) : Ty Unit → W → Prop
  | .top, _ => True
  | .atom _, x => T.marked x
  | .meet c e, x => Sat T c x ∧ Sat T e x
  | .arr c e, x => ∀ y, Sat T c y → Sat T e (T.op x y)

theorem greatest (T : Table W) (c : Ty Unit) : Sat T c T.z := by
  induction c with
  | top => exact True.intro
  | atom => exact T.yes
  | meet _ _ h k => exact ⟨h,k⟩
  | arr _ _ _ k =>
    intro y _
    rw [T.z_row]
    exact k

theorem least (T : Table W) (c : Ty Unit) : Sat T c T.m → ∀ x, Sat T c x := by
  induction c with
  | top => exact fun _ _ => True.intro
  | atom => exact fun h => False.elim (T.no h)
  | meet _ _ h k => exact fun e x => ⟨h e.1 x, k e.2 x⟩
  | arr _ _ _ k =>
    intro e _ y hy
    have out := e y hy
    rw [T.m_row] at out
    exact k out _

structure Certificate (T : Table W) (r : Ty Unit) where
  d : W
  h : W
  f : W
  expansion : ∀ x, Sat T a x ↔ Sat T (arr a r) x
  d_row : ∀ x, T.op d x = T.op x x
  f_row : ∀ x, T.op f x = T.op h (T.op x x)
  diagonal : T.op f f = T.m
  accept : Sat T a d
  reject : ¬ Sat T b d

variable {T : Table W} {r : Ty Unit}

theorem sound_below (k : Certificate T r) {w c e} (h : Below (singleRules w r) c e) :
    ∀ x, Sat T c x → Sat T e x := by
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
  | unfoldAt => exact fun x => (k.expansion x).mp
  | foldAt => exact fun x => (k.expansion x).mpr

def extend (ρ : Nat → W) (x : W) : Nat → W
  | 0 => x
  | i+1 => ρ i

/-- A certificate for an upper bound. Every type contains z, so a subterm
    can be left unexamined at z. The lambda clause checks every input. -/
inductive Eval (T : Table W) : (Nat → W) → Tm → W → Prop where
  | any {ρ t} : Eval T ρ t T.z
  | var {ρ} (i) : Eval T ρ (.var i) (ρ i)
  | app {ρ t u x y} : Eval T ρ t x → Eval T ρ u y → Eval T ρ (.app t u) (T.op x y)
  | lam {ρ t x} : (∀ y, Eval T (extend ρ y) t (T.op x y)) → Eval T ρ (.lam t) x

theorem sound_has (k : Certificate T r) {w Γ t c} (h : Has (singleRules w r) Γ t c) :
    ∀ {ρ x}, Eval T ρ t x → (∀ i, Sat T (Γ i) (ρ i)) → Sat T c x := by
  induction h with
  | var i =>
    intro ρ x ev ok
    cases ev with
    | any => exact greatest _ _
    | var => exact ok i
  | top => exact fun _ _ => True.intro
  | intro _ ih =>
    intro ρ x ev ok
    cases ev with
    | any => exact greatest _ _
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
    | any => exact greatest _ _
    | app f a => exact l f ok _ (r a ok)
  | pair _ _ l r => exact fun ev ok => ⟨l ev ok, r ev ok⟩
  | weaken _ sub ih => exact fun ev ok => sound_below k sub _ (ih ev ok)

theorem eval_delta (k : Certificate T r) (ρ) : Eval T ρ delta k.d := by
  apply Eval.lam
  intro x
  rw [k.d_row]
  exact .app (.var 0) (.var 0)

theorem eval_omega (k : Certificate T r) (ρ) : Eval T ρ omega (T.op k.d k.d) :=
  .app (eval_delta k ρ) (eval_delta k ρ)

theorem eval_arm (k : Certificate T r) {H} (e : ∀ ρ, Eval T ρ H k.h) (ρ) :
    Eval T ρ (arm H) k.f := by
  apply Eval.lam
  intro x
  rw [k.f_row]
  exact .app (e _) (.app (.var 0) (.var 0))

theorem eval_fix (k : Certificate T r) {H} (e : ∀ ρ, Eval T ρ H k.h) (ρ) :
    Eval T ρ (fixTerm H) T.m := by
  rw [← k.diagonal]
  exact .app (eval_arm k e ρ) (eval_arm k e ρ)

/-- In either table a certificate at m excludes every proposed old explanation. -/
theorem old_gap (k : Certificate T r) {w H} (e : ∀ ρ, Eval T ρ H k.h)
    (c) (h : Has (singleRules w r) emptyBasis (fixTerm H) c)
    (le : Below (singleRules w r) (meet c a) b) : False := by
  have hc := sound_has k h (eval_fix k e (fun _ => T.z)) (fun _ => True.intro)
  exact k.reject (sound_below k le k.d ⟨least T c hc k.d, k.accept⟩)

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

def original : Table V := ⟨op, marked, z, m, fun _ => rfl, fun _ => rfl,
  True.intro, fun h => h⟩

theorem expansion (x) : Sat original a x ↔ Sat original (arr a (arr a b)) x := by
  constructor
  · intro hx
    cases x with
    | z => exact greatest _ _
    | d =>
      intro y hy
      cases y with
      | z => exact greatest _ _
      | d =>
        intro w hw
        cases w with
        | z => exact greatest _ _
        | d => exact fun _ _ => True.intro
        | _ => exact False.elim hw
      | _ => exact False.elim hy
    | _ => exact False.elim hx
  · intro h
    have k := h d True.intro d True.intro d True.intro
    cases x with
    | d | z => exact True.intro
    | _ => exact False.elim k

def first : Certificate original (arr a b) :=
  ⟨d, o, f, expansion, d_row, f_row, rfl, True.intro, fun h => h d True.intro⟩

namespace Unary

/-- For the shorter equation a ~ a → (top → a), only five values are needed. -/
inductive Value where
  | d | o | f | m | z

open Value

def entry (cd co cf cm cz : Value) : Value → Value
  | .d => cd
  | .o => co
  | .f => cf
  | .m => cm
  | .z => cz

def applyRow : Value → Value → Value
  | .d => entry .o .d .m .m .z
  | .o => fun _ => .d
  | .f => entry .d .o .m .m .z
  | .m => fun _ => .m
  | .z => fun _ => .z

def member : Value → Prop
  | .d | .z => True
  | .o | .f | .m => False

def table : Table Value := ⟨applyRow, member, .z, .m, fun _ => rfl, fun _ => rfl,
  True.intro, fun h => h⟩

theorem equation (x) : Sat table a x ↔ Sat table (arr a b) x := by
  constructor
  · intro hx
    cases x with
    | z => exact greatest _ _
    | d =>
      intro y hy
      cases y with
      | z => exact greatest _ _
      | d => exact fun _ _ => True.intro
      | _ => exact False.elim hy
    | _ => exact False.elim hx
  · intro h
    have k := h .d True.intro .d True.intro
    cases x with
    | d | z => exact True.intro
    | _ => exact False.elim k

def cert : Certificate table b :=
  ⟨.d, .d, .f, equation, (by intro x; cases x <;> rfl), (by intro x; cases x <;> rfl),
    rfl, True.intro, fun h => h .d True.intro⟩

theorem head (P ρ) : Eval table ρ (.app omega P) cert.h :=
  .app (eval_omega cert ρ) .any

end Unary
end Easy19.Test
