import Easy19.Sequence

/- Graph-model refinement. We prove the orthogonal representatives directly.
   The model existence theorem of Berline and Salibra stays an explicit input. -/
namespace Easy19.Graph
open Tm

abbrev Env (D : Type) := Nat → D → Prop

/-- Lists present finite sets. Equality of codes is equivalent to equality
    of the two finite sets by membership and equality of the results. -/
structure Web (D : Type) where
  pair : List D → D → D
  inj : ∀ {a b x y}, pair a x = pair b y ↔ (∀ z, z ∈ a ↔ z ∈ b) ∧ x = y

variable {D : Type}

def bind (ρ : Env D) (a : List D) : Env D
  | 0 => fun x => x ∈ a
  | i+1 => ρ i

def denotes (p : Web D) : Tm → Env D → D → Prop
  | var i, ρ, x => ρ i x
  | app t u, ρ, x => ∃ a, denotes p t ρ (p.pair a x) ∧ ∀ y, y ∈ a → denotes p u ρ y
  | lam t, ρ, x => ∃ a y, x = p.pair a y ∧ denotes p t (bind ρ a) y

theorem mono {p : Web D} {ρ σ t x} (e : denotes p t ρ x)
    (m : ∀ i z, ρ i z → σ i z) : denotes p t σ x := by
  induction t generalizing ρ σ x with
  | var => exact m _ _ e
  | app t u l r =>
    obtain ⟨a, f, input⟩ := e
    exact ⟨a,l f m,fun y h => r (input y h) m⟩
  | lam t ih =>
    obtain ⟨a, y, eq, body⟩ := e
    refine ⟨a,y,eq,ih body ?_⟩
    intro i z
    cases i with
    | zero => exact fun h => h
    | succ i => exact m i z

theorem at_pair {p : Web D} {t ρ a x} :
    denotes p (lam t) ρ (p.pair a x) ↔ denotes p t (bind ρ a) x := by
  constructor
  · rintro ⟨b,y,h,k⟩
    obtain ⟨eq,rfl⟩ := p.inj.mp h
    apply mono k
    intro i z
    cases i with
    | zero => exact (eq z).mpr
    | succ _ => exact fun h => h
  · exact fun h => ⟨a,x,rfl,h⟩

/-- Empty or singleton domains suffice for every token used here. -/
inductive Token (D : Type) where
  | atom : D → Token D
  | empty : Token D → Token D
  | one : Token D → Token D → Token D

def flatten (p : Web D) : Token D → D
  | .atom x => x
  | .empty t => p.pair [] (flatten p t)
  | .one s t => p.pair [flatten p s] (flatten p t)

def probe (d : D) : Nat → Token D
  | 0 => .one (.atom d) (.empty (.atom d))
  | n+1 => .empty (.one (.one (probe d n) (.atom d)) (.atom d))

theorem singleton {x y : D} (h : x ∈ [y]) : x = y := by
  cases h with
  | head => rfl
  | tail _ h => cases h

theorem one_input {p : Web D} {ρ x d t} :
    denotes p (app (var 0) t) (bind ρ [p.pair [x] d]) d ↔
      denotes p t (bind ρ [p.pair [x] d]) x := by
  constructor
  · rintro ⟨a,h,k⟩
    have eq : p.pair a d = p.pair [x] d := singleton h
    exact k x (((p.inj.mp eq).1 x).mpr (.head _))
  · exact fun h => ⟨[x], List.Mem.head _, fun y hy => (singleton hy).symm ▸ h⟩

/-- A single symbolic token per numeral works in every graph web, before
    making any commitment about the injection. Compare BS, Definition 32. -/
theorem orthogonal (p : Web D) (d : D) (i j : Nat) (ρ : Env D) :
    denotes p (number j) ρ (flatten p (probe d i)) ↔ i = j := by
  induction i generalizing j ρ with
  | zero =>
    cases j with
    | zero =>
      exact ⟨fun _ => rfl,fun _ => at_pair.mpr (at_pair.mpr (List.Mem.head _))⟩
    | succ j =>
      constructor
      · intro h
        obtain ⟨_,bad,_⟩ := at_pair.mp (at_pair.mp h)
        cases bad
      · intro h; cases h
  | succ i ih =>
    cases j with
    | zero =>
      constructor
      · intro h
        have bad := at_pair.mp (at_pair.mp h)
        cases bad
      · intro h; cases h
    | succ j =>
      constructor
      · intro h
        have k := one_input.mp (at_pair.mp (at_pair.mp h))
        exact congrArg Nat.succ ((ih j _).mp k)
      · intro h
        apply at_pair.mpr
        apply at_pair.mpr
        apply one_input.mpr
        exact (ih j _).mpr (Nat.succ.inj h)

def theory (p : Web Nat) (s t : Tm) :=
  ∀ ρ x, denotes p s ρ x ↔ denotes p t ρ x

def InGraph (R : Tm → Tm → Prop) := ∃ p : Web Nat, R = theory p

/-- Sufficient instance of the graph-easiness theorem for the empty partial
    pair, with the usual graph-model soundness and nontriviality included. -/
def GraphInput :=
  ∀ u : Nat → Tm, (∀ i, Closed (u i)) →
    (∃ e : Nat → Token Nat, ∀ (p : Web Nat) i j ρ,
      denotes p (u j) ρ (flatten p (e i)) ↔ i = j) →
    EasyIn InGraph (fun i => app omega (u i))

theorem conditional (bs : GraphInput) (w : Version) :
    EasyIn InGraph Sequence.E ∧ ∀ i, ¬ FilterSimple w (Sequence.E i) :=
  Family.transfer (bs number Sequence.closed_number ⟨probe 0, fun p => orthogonal p 0⟩) w

end Easy19.Graph
