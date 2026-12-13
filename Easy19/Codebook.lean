import Easy19.Gain

/- Finite syntactic labels for the countable filter construction.
   Tm serves only as a three-constructor tree. No reductions are used. -/
namespace Easy19.Codebook
open Ty

def offset : Nat → Nat
  | 0 => 0
  | n+1 => offset n + n + 1

def pair (x y : Nat) := offset (x+y) + y

theorem offset_mono {a b} (h : a ≤ b) : offset a ≤ offset b := by
  induction h with
  | refl => exact .refl
  | step _ ih => exact Nat.le_trans ih (Nat.le.step (Nat.le_add_right _ _))

theorem before {a b x y} (h : a+b < x+y) : pair a b < pair x y := by
  have endpt : pair a b < offset (a+b+1) :=
    Nat.succ_le_succ (Nat.add_le_add_left (Nat.le_add_left _ _) _)
  exact Nat.lt_of_lt_of_le endpt (Nat.le_trans (offset_mono h) (Nat.le_add_right _ _))

theorem cancel {i a b : Nat} (e : i+a = i+b) : a = b := by
  cases Nat.lt_trichotomy a b with
  | inl h => exact False.elim (Nat.ne_of_lt (Nat.add_lt_add_left h i) e)
  | inr h =>
    cases h with
    | inl h => exact h
    | inr h => exact False.elim (Nat.ne_of_lt (Nat.add_lt_add_left h i) e.symm)

theorem inj {a b x y} (e : pair a b = pair x y) : a = x ∧ b = y := by
  have eq : a+b = x+y := by
    cases Nat.lt_trichotomy (a+b) (x+y) with
    | inl h => exact False.elim (Nat.ne_of_lt (before h) e)
    | inr h =>
      cases h with
      | inl k => exact k
      | inr k => exact False.elim (Nat.ne_of_lt (before k) e.symm)
  unfold pair at e
  rw [eq] at e
  have b' := cancel e
  cases b'
  rw [Nat.add_comm a b, Nat.add_comm x b] at eq
  exact ⟨cancel eq,rfl⟩

def index : Tm → Nat
  | .var n => pair 0 n
  | .lam t => pair 1 (index t)
  | .app t u => pair 2 (pair (index t) (index u))

theorem distinct (i) (e : Nat.succ i = 0) : False :=
  Nat.ne_of_lt (Nat.zero_lt_succ i) e.symm

theorem index_inj (t u) (h : index t = index u) : t = u := by
  induction t generalizing u with
  | var i =>
    cases u with
    | var j => exact congrArg Tm.var (inj h).2
    | app => exact False.elim (distinct 1 (inj h).1.symm)
    | lam => exact False.elim (distinct 0 (inj h).1.symm)
  | lam t ih =>
    cases u with
    | lam u => exact congrArg Tm.lam (ih u (inj h).2)
    | app => exact False.elim (distinct 0 (Nat.succ.inj (inj h).1.symm))
    | var => exact False.elim (distinct 0 (inj h).1)
  | app t v l r =>
    cases u with
    | var => exact False.elim (distinct 1 (inj h).1)
    | lam => exact False.elim (distinct 0 (Nat.succ.inj (inj h).1))
    | app x y =>
      have k := inj (inj h).2
      exact appEq (l x k.1) (r y k.2)

def storeTy : Ty Tm → Tm
  | top => .var 0
  | atom i => .lam i
  | arr a b => .app (.lam (storeTy a)) (storeTy b)
  | meet a b => .app (.app (.var 0) (storeTy a)) (storeTy b)

def readTy : Tm → Ty Tm
  | .var _ => top
  | .lam i => atom i
  | .app (.lam a) b => arr (readTy a) (readTy b)
  | .app (.app _ a) b => meet (readTy a) (readTy b)
  | .app (.var _) _ => top

theorem restore (t) : readTy (storeTy t) = t := by
  induction t with
  | top | atom => rfl
  | arr a b l r =>
    change arr (readTy (storeTy a)) (readTy (storeTy b)) = _
    rw [l,r]
  | meet a b l r =>
    change meet (readTy (storeTy a)) (readTy (storeTy b)) = _
    rw [l,r]

def pack : Option (Ty Tm) → Tm
  | none => .var 0
  | some t => .lam (storeTy t)

def unpack : Tm → Option (Ty Tm)
  | .lam t => some (readTy t)
  | .var _ => none
  | .app _ _ => none

theorem restore_option (c) : unpack (pack c) = c := by
  cases c with
  | none => rfl
  | some t => exact congrArg some (restore t)

variable {A B C : Type}

theorem pairEq {a b : A} {x y : B} (f : A → B → C) (l : a = b) (r : x = y) :
    f a x = f b y := by cases l; cases r; rfl

def send (f : A → B) (x : Option (Ty A)) := x.map (Ty.map f)

theorem composition (f : A → B) (g : B → C) (x : Ty A) :
    (x.map f).map g = x.map (fun i => g (f i)) := by
  induction x with
  | atom | top => rfl
  | arr _ _ l r => exact pairEq Ty.arr l r
  | meet _ _ l r => exact pairEq Ty.meet l r

theorem composed (f : A → B) (g : B → C) (x) :
    send g (send f x) = send (fun i => g (f i)) x := by
  cases x with
  | none => rfl
  | some x => exact congrArg some (composition f g x)

theorem map_injective {f : A → B} (inj : ∀ i j, f i = f j → i = j)
    (x y : Ty A) (e : x.map f = y.map f) : x = y := by
  induction x generalizing y with
  | top => cases y <;> cases e; rfl
  | atom i =>
    cases y with
    | atom j => exact congrArg atom (inj i j (Ty.atom.inj e))
    | _ => cases e
  | arr x z l r =>
    cases y with
    | arr u v => exact pairEq arr (l u (Ty.arr.inj e).1) (r v (Ty.arr.inj e).2)
    | _ => cases e
  | meet x z l r =>
    cases y with
    | meet u v => exact pairEq meet (l u (Ty.meet.inj e).1) (r v (Ty.meet.inj e).2)
    | _ => cases e

theorem send_injective {f : A → B} (inj : ∀ i j, f i = f j → i = j)
    {x y} (e : send f x = send f y) : x = y := by
  cases x with
  | none => cases y <;> cases e; rfl
  | some x =>
    cases y with
    | none => cases e
    | some y => exact congrArg some (map_injective inj x y (Option.some.inj e))

end Easy19.Codebook
