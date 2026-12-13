import Easy19.Comparison

/- Fresh recursive atom, following Alessi and Lusin, Def. 4.2.
   Conservativity uses two finite approximations with opposite variance. -/
namespace Easy19.Fresh
open Ty
variable {A B : Type}

def liftB (i : A → B) (p : Branch A) : Branch B := (p.1.map i, p.2.map i)

theorem map_const (i : A → B) (x : Option A) :
    constTy (x.map i) = (constTy x).map i := by cases x <;> rfl

theorem map_arrows (i : A → B) (l : List (Branch A)) :
    arrows (l.map (liftB i)) = (arrows l).map i := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    cases p with
    | mk c b =>
      cases l with
      | nil => exact congrArg (fun a => arr a (b.map i)) (map_const i c)
      | cons q t =>
        change meet (arr (constTy (c.map i)) (b.map i)) (arrows ((q::t).map (liftB i))) =
          meet (arr ((constTy c).map i) (b.map i)) ((arrows (q::t)).map i)
        rw [map_const, ih]

def onSome (p : A → Prop) : Option A → Prop
  | none => False
  | some a => p a

def extend (R : Rules A) (c : Ty A) : Rules (Option A) where
  expand
    | none => [(some none, c.map some)]
    | some a => (R.expand a).map (liftB some)
  edge x y := onSome (fun a => onSome (R.edge a) y) x

variable {R : Rules A} {c : Ty A}

theorem preserve {a b} (h : Below R a b) :
    Below (extend R c) (a.map some) (b.map some) := by
  induction h with
  | refl => exact .refl _
  | trans _ _ l r => exact .trans l r
  | idem => exact .idem _
  | left => exact .left _ _
  | right => exact .right _ _
  | mono _ _ l r => exact .mono l r
  | all => exact .all _
  | eta => exact .eta
  | dist => exact .dist _ _ _
  | arrow _ _ l r => exact .arrow l r
  | atomLe e => exact .atomLe e
  | unfoldAt i =>
    rw [← map_arrows]
    exact .unfoldAt (some i)
  | foldAt i =>
    rw [← map_arrows]
    exact .foldAt (some i)

/-- U starts at top. U(n+1) applies the antitone arrow operation twice. -/
def upper (c : Ty A) : Nat → Ty A
  | 0 => top
  | n+1 => arr (arr (upper c n) c) c

def lower (c : Ty A) (n : Nat) := arr (upper c n) c

theorem upper_step (R : Rules A) (c : Ty A) (n) :
    Below R (upper c (n+1)) (upper c n) := by
  induction n with
  | zero => exact .all _
  | succ n ih => exact .arrow (.arrow ih (.refl _)) (.refl _)

theorem upper_down {n m} (r : n ≤ m) : Below R (upper c m) (upper c n) := by
  induction r with
  | refl => exact .refl _
  | step _ h => exact .trans (upper_step _ _ _) h

theorem lower_up {n m} (r : n ≤ m) : Below R (lower c n) (lower c m) :=
  .arrow (upper_down r) (.refl _)

/-- Evaluate the fresh name with x in positive positions, y in negative ones. -/
def approx (x y : Ty A) : Ty (Option A) → Ty A
  | top => top
  | atom none => x
  | atom (some a) => atom a
  | meet a b => meet (approx x y a) (approx x y b)
  | arr a b => arr (approx y x a) (approx x y b)

theorem unchanged (x y t : Ty A) : approx x y (t.map some) = t := by
  induction t generalizing x y with
  | atom | top => rfl
  | meet a b h k =>
    change meet (approx x y (a.map some)) (approx x y (b.map some)) = _
    rw [h, k]
  | arr a b h k =>
    change arr (approx y x (a.map some)) (approx x y (b.map some)) = _
    rw [h, k]

theorem vary {x y z w : Ty A} (l : Below R x z) (r : Below R w y) (t) :
    Below R (approx x y t) (approx z w t) := by
  induction t generalizing x y z w with
  | top => exact .refl _
  | atom i => cases i with
    | none => exact l
    | some => exact .refl _
  | meet _ _ h k => exact .mono (h l r) (k l r)
  | arr _ _ h k => exact .arrow (h r l) (k l r)

def lo (c : Ty A) n := approx (lower c n) (upper c n)
def hi (c : Ty A) n := approx (upper c n) (lower c n)

def Bounds (R : Rules A) (c : Ty A) (s t : Ty (Option A)) (n m : Nat) :=
  Below R (lo c n s) (lo c m t) ∧ Below R (hi c m s) (hi c n t)

theorem Bounds.more {s t n m k} (h : Bounds R c s t n m) (r : m ≤ k) : Bounds R c s t n k :=
  ⟨h.1.trans (vary (lower_up r) (upper_down r) t),
    (vary (upper_down r) (lower_up r) s).trans h.2⟩

theorem old {a b : Ty A} (h : Below R a b) (n m) :
    Bounds R c (a.map some) (b.map some) n m := by
  unfold Bounds lo hi
  rw [unchanged, unchanged, unchanged, unchanged]
  exact ⟨h,h⟩

theorem common (n m : Nat) : ∃ k, n ≤ k ∧ m ≤ k :=
  (Nat.le_total n m).elim (fun h => ⟨m,h,.refl⟩) (fun h => ⟨n,.refl,h⟩)

/-- An intermediate type in a transitivity step may mention the fresh name.
    Choose the later approximation *after* passing through that type. -/
theorem bounds {s t} (h : Below (extend R c) s t) : ∀ n, ∃ m, Bounds R c s t n m := by
  induction h with
  | refl => exact fun n => ⟨n, .refl _, .refl _⟩
  | trans _ _ l r =>
    intro n
    obtain ⟨j, a⟩ := l n
    obtain ⟨m, e⟩ := r j
    obtain ⟨k, b⟩ := r n
    obtain ⟨s, f⟩ := l k
    obtain ⟨u, um, us⟩ := common m s
    exact ⟨u, a.1.trans (e.more um).1, (f.more us).2.trans b.2⟩
  | idem => exact fun n => ⟨n, .idem _, .idem _⟩
  | left => exact fun n => ⟨n, .left _ _, .left _ _⟩
  | right => exact fun n => ⟨n, .right _ _, .right _ _⟩
  | all => exact fun n => ⟨n, .all _, .all _⟩
  | eta => exact fun n => ⟨n, .eta, .eta⟩
  | dist => exact fun n => ⟨n, .dist _ _ _, .dist _ _ _⟩
  | mono _ _ l r =>
    intro n
    obtain ⟨j, l⟩ := l n
    obtain ⟨k, r⟩ := r n
    obtain ⟨u, uj, uk⟩ := common j k
    have x := l.more uj
    have y := r.more uk
    exact ⟨u, .mono x.1 y.1, .mono x.2 y.2⟩
  | arrow _ _ l r =>
    intro n
    obtain ⟨j, l⟩ := l n
    obtain ⟨k, r⟩ := r n
    obtain ⟨u, uj, uk⟩ := common j k
    have x := l.more uj
    have y := r.more uk
    exact ⟨u, .arrow x.2 y.1, .arrow x.1 y.2⟩
  | @atomLe i j e =>
    intro n
    cases i with
    | none => exact False.elim e
    | some i =>
      cases j with
      | none => exact False.elim e
      | some j => exact ⟨n, .atomLe e, .atomLe e⟩
  | unfoldAt i =>
    intro n
    cases i with
    | some i =>
      change ∃ m, Bounds R c ((atom i).map some) (arrows ((R.expand i).map (liftB some))) n m
      rw [map_arrows]
      exact ⟨n, old (.unfoldAt i) n n⟩
    | none =>
      refine ⟨n+1, ?_, ?_⟩
      · change Below R (lower c n) (arr (upper c (n+1)) (approx (lower c (n+1)) (upper c (n+1)) (c.map some)))
        rw [unchanged]
        exact lower_up (Nat.le_succ n)
      · change Below R (upper c (n+1)) (arr (lower c n) (approx (upper c n) (lower c n) (c.map some)))
        rw [unchanged]
        exact .refl _
  | foldAt i =>
    intro n
    cases i with
    | some i =>
      change ∃ m, Bounds R c (arrows ((R.expand i).map (liftB some))) ((atom i).map some) n m
      rw [map_arrows]
      exact ⟨n, old (.foldAt i) n n⟩
    | none =>
      refine ⟨n, ?_, ?_⟩
      · change Below R (arr (upper c n) (approx (lower c n) (upper c n) (c.map some))) (lower c n)
        rw [unchanged]
        exact .refl _
      · change Below R (arr (lower c n) (approx (upper c n) (lower c n) (c.map some))) (upper c n)
        rw [unchanged]
        exact upper_step _ _ n

theorem reflect {a b : Ty A} (h : Below (extend R c) (a.map some) (b.map some)) : Below R a b := by
  obtain ⟨_, e, _⟩ := bounds h 0
  unfold lo at e
  rw [unchanged, unchanged] at e
  exact e

theorem conservative (R : Rules A) (c) : Conservative R (extend R c) some :=
  ⟨fun _ _ h => Option.some.inj h, fun _ _ => ⟨preserve, reflect⟩⟩

end Easy19.Fresh
