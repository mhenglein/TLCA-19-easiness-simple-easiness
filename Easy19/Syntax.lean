/- Untyped lambda terms. A free index i under n binders is represented by n+i. -/
namespace Easy19

inductive Tm where
  | var : Nat → Tm
  | app : Tm → Tm → Tm
  | lam : Tm → Tm

open Tm

theorem appEq {a b c d : Tm} (h : a = b) (k : c = d) : app a c = app b d := by
  cases h; cases k; rfl

def Scoped : Nat → Tm → Prop
  | n, var i => i < n
  | n, app t u => Scoped n t ∧ Scoped n u
  | n, lam t => Scoped (n+1) t

def Closed := Scoped 0

def upR (r : Nat → Nat) : Nat → Nat
  | 0 => 0
  | i+1 => r i + 1

def ren (r : Nat → Nat) : Tm → Tm
  | var i => var (r i)
  | app t u => app (ren r t) (ren r u)
  | lam t => lam (ren (upR r) t)

def up (s : Nat → Tm) : Nat → Tm
  | 0 => var 0
  | i+1 => ren Nat.succ (s i)

def sub (s : Nat → Tm) : Tm → Tm
  | var i => s i
  | app t u => app (sub s t) (sub s u)
  | lam t => lam (sub (up s) t)

def single (u : Tm) : Nat → Tm
  | 0 => u
  | i+1 => var i

def plug (t u : Tm) := sub (single u) t

theorem ren_scope {t : Tm} {n : Nat} (h : Scoped n t) (r : Nat → Nat)
    (hr : ∀ i, i < n → r i = i) : ren r t = t := by
  induction t generalizing n r with
  | var i => exact congrArg var (hr i h)
  | app t u ht hu => exact appEq (ht h.1 r hr) (hu h.2 r hr)
  | lam t ht =>
    apply congrArg lam
    apply ht (n := n+1) h
    intro i hi
    cases i with
    | zero => rfl
    | succ i => exact congrArg Nat.succ (hr i (Nat.lt_of_succ_lt_succ hi))

theorem sub_scope {t : Tm} {n : Nat} (h : Scoped n t) (s : Nat → Tm)
    (hs : ∀ i, i < n → s i = var i) : sub s t = t := by
  induction t generalizing n s with
  | var i => exact hs i h
  | app t u ht hu => exact appEq (ht h.1 s hs) (hu h.2 s hs)
  | lam t ht =>
    apply congrArg lam
    apply ht (n := n+1) h
    intro i hi
    cases i with
    | zero => rfl
    | succ i => exact congrArg (ren Nat.succ) (hs i (Nat.lt_of_succ_lt_succ hi))

theorem Closed.ren_eq {t} (h : Closed t) (r) : ren r t = t :=
  ren_scope h r (fun i hi => False.elim (Nat.not_lt_zero i hi))

theorem Closed.sub_eq {t} (h : Closed t) (s) : sub s t = t :=
  sub_scope h s (fun i hi => False.elim (Nat.not_lt_zero i hi))

theorem Scoped.weaken {t n} (h : Scoped n t) : Scoped (n+1) t := by
  induction t generalizing n with
  | var i => exact Nat.lt_succ_of_lt h
  | app _ _ ht hu => exact ⟨ht h.1, hu h.2⟩
  | lam _ ht => exact ht (n := n+1) h

theorem rr (t : Tm) {r p q : Nat → Nat} (e : ∀ i, r (p i) = q i) :
    ren r (ren p t) = ren q t := by
  induction t generalizing r p q with
  | var i => exact congrArg var (e i)
  | app _ _ ht hu => exact appEq (ht e) (hu e)
  | lam t ht =>
    apply congrArg lam
    apply ht
    intro i
    cases i with
    | zero => rfl
    | succ i => exact congrArg Nat.succ (e i)

theorem rs (t : Tm) {r : Nat → Nat} {s p : Nat → Tm} (e : ∀ i, ren r (s i) = p i) :
    ren r (sub s t) = sub p t := by
  induction t generalizing r s p with
  | var i => exact e i
  | app _ _ ht hu => exact appEq (ht e) (hu e)
  | lam t ht =>
    apply congrArg lam
    apply ht
    intro i
    cases i with
    | zero => rfl
    | succ i =>
      change ren (upR r) (ren Nat.succ (s i)) = ren Nat.succ (p i)
      rw [← e i, rr _ (r := upR r) (p := Nat.succ) (q := fun j => (r j).succ) (fun _ => rfl),
          rr _ (r := Nat.succ) (p := r) (q := fun j => (r j).succ) (fun _ => rfl)]

theorem sr (t : Tm) {s : Nat → Tm} {r : Nat → Nat} {p : Nat → Tm}
    (e : ∀ i, s (r i) = p i) : sub s (ren r t) = sub p t := by
  induction t generalizing r s p with
  | var i => exact e i
  | app _ _ ht hu => exact appEq (ht e) (hu e)
  | lam t ht =>
    apply congrArg lam
    apply ht
    intro i
    cases i with
    | zero => rfl
    | succ i => exact congrArg (ren Nat.succ) (e i)

theorem ss (t : Tm) {s p q : Nat → Tm} (e : ∀ i, sub s (p i) = q i) :
    sub s (sub p t) = sub q t := by
  induction t generalizing s p q with
  | var i => exact e i
  | app _ _ ht hu => exact appEq (ht e) (hu e)
  | lam t ht =>
    apply congrArg lam
    apply ht
    intro i
    cases i with
    | zero => rfl
    | succ i =>
      change sub (up s) (ren Nat.succ (p i)) = ren Nat.succ (q i)
      rw [← e i, sr _ (p := fun j => ren Nat.succ (s j)) (fun _ => rfl),
          rs _ (p := fun j => ren Nat.succ (s j)) (fun _ => rfl)]

theorem sub_vars (t : Tm) {s : Nat → Tm} (e : ∀ i, s i = var i) : sub s t = t := by
  induction t generalizing s with
  | var i => exact e i
  | app _ _ ih ih' => exact appEq (ih e) (ih' e)
  | lam t ih =>
    apply congrArg lam
    apply ih
    intro i
    cases i with
    | zero => rfl
    | succ i => exact congrArg (ren Nat.succ) (e i)

theorem ren_plug (r : Nat → Nat) (t u : Tm) :
    ren r (plug t u) = plug (ren (upR r) t) (ren r u) := by
  unfold plug
  rw [rs _ (p := fun i => ren r (single u i)) (fun _ => rfl)]
  exact (sr t (by intro i; cases i <;> rfl)).symm

theorem sub_plug (s : Nat → Tm) (t u : Tm) :
    sub s (plug t u) = plug (sub (up s) t) (sub s u) := by
  unfold plug
  rw [ss _ (q := fun i => sub s (single u i)) (fun _ => rfl)]
  symm
  apply ss
  intro i
  cases i with
  | zero => rfl
  | succ i =>
    change sub (single (sub s u)) (ren Nat.succ (s i)) = s i
    exact (sr (s i) (s := single (sub s u)) (r := Nat.succ) (p := var) (fun _ => rfl)).trans
      (sub_vars _ (fun _ => rfl))

/-- Scott numerals, used for sequences and for the syntax quotation. -/
def number : Nat → Tm
  | 0 => lam (lam (var 1))
  | n+1 => lam (lam (app (var 0) (number n)))

def I := lam (var 0)
def K := lam (lam (var 1))
def F := lam (lam (var 0))
def xx := app (var 0) (var 0)
def delta := lam xx
def omega := app delta delta
def D := lam (app omega xx)
def M := app D D

theorem delta_closed : Closed delta := ⟨Nat.zero_lt_succ _, Nat.zero_lt_succ _⟩
theorem omega_closed : Closed omega := ⟨delta_closed, delta_closed⟩
theorem D_closed : Closed D := ⟨Scoped.weaken omega_closed, delta_closed⟩
theorem M_closed : Closed M := ⟨D_closed, D_closed⟩

/-- Least congruence with beta, substitution, and one extra equation. -/
inductive Theory (E N : Tm) : Tm → Tm → Prop where
  | refl (t) : Theory E N t t
  | symm {t u} : Theory E N t u → Theory E N u t
  | trans {t u v} : Theory E N t u → Theory E N u v → Theory E N t v
  | app {t u v w} : Theory E N t u → Theory E N v w →
      Theory E N (.app t v) (.app u w)
  | lam {t u} : Theory E N t u → Theory E N (.lam t) (.lam u)
  | subst (s) {t u} : Theory E N t u → Theory E N (sub s t) (sub s u)
  | beta (t u) : Theory E N (.app (.lam t) u) (plug t u)
  | extra : Theory E N E N

def Beta := Theory I I
def Consistent (E N : Tm) := ¬ ∀ t u, Theory E N t u
def Easy (E : Tm) := Closed E ∧ ∀ N, Closed N → Consistent E N

inductive Neutral : Tm → Prop where
  | head (i) : Neutral (.var i)
  | more {t} (u) : Neutral t → Neutral (.app t u)

inductive HeadNormal : Tm → Prop where
  | body {t} : Neutral t → HeadNormal t
  | bind {t} : HeadNormal t → HeadNormal (.lam t)

def Unsolvable (t : Tm) := ¬ ∃ h, HeadNormal h ∧ Beta t h

end Easy19
