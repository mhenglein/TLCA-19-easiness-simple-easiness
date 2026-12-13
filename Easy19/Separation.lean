import Easy19.Test

namespace Easy19
open Ty

/-- Expanding the head redex on the diagonal, without assuming subject expansion. -/
theorem fixed_forces {A : Type} {R : Rules A} {H : Tm} {a b}
    (arrow : ∀ Γ, Has R Γ H (arr a b))
    (h : Has R emptyBasis (fixTerm H) a) :
    Has R emptyBasis (fixTerm H) b := by
  obtain ⟨p, f, x⟩ := application_generation h
  let q := meet p (arr p a)
  have y : Has R (push q emptyBasis) (.var 0) q := .var 0
  have body : Has R (push q emptyBasis) xx a :=
    .elim (.weaken y (.right _ _)) (.weaken y (.left _ _))
  have g : Has R emptyBasis (arm H) (arr q b) := .intro (.elim (arrow _) body)
  exact .elim g (.pair x f)

/-- One expansion a ~ a → c gives Ω any prescribed type c. -/
theorem omega_arrow {A : Type} {R : Rules A} {a c}
    (out : Below R a (arr a c)) (back : Below R (arr a c) a)
    (Γ : Basis A) : Has R Γ omega c := by
  have v : Has R (push a Γ) (.var 0) a := .var 0
  have d : Has R Γ delta (arr a c) := .intro (.elim (.weaken v out) v)
  exact .elim d (.weaken d back)

namespace Test

theorem forced {w} (U : EITT w) (i : Unit → U.Name)
    (cons : Conservative (rules w) U.rules i)
    (h : Has U.rules emptyBasis M (a.map i)) : Has U.rules emptyBasis M (b.map i) := by
  have out : Below (rules w) a (arr a (arr a b)) := .unfoldAt ()
  have back : Below (rules w) (arr a (arr a b)) a := .foldAt ()
  exact fixed_forces (H := omega)
    (omega_arrow ((cons.2 _ _).mp out) ((cons.2 _ _).mp back)) h

theorem impossible (w : Version) : ¬ CanExtend (base w) M a :=
  obstruction (base w) a b (forced (w := w)) (old_gap (w := w))

end Test

theorem no_pointwise (w : Version) : ¬ Pointwise w M :=
  fun h => Test.impossible w (h.2.2 (Test.base w) Test.a)

theorem no_scheme (w : Version) : ¬ ByScheme w M :=
  fun h => no_pointwise w (scheme_pointwise h)

/-- The same concrete syntax tree in all three conjuncts. -/
theorem separation : Easy M ∧ ¬ SimpleEasy M ∧ ¬ SimpleEasyCS M :=
  ⟨M_easy, no_scheme .primitive, no_pointwise .derived⟩

theorem all_readings (w : Version) : Easy M ∧ ¬ ByScheme w M ∧ ¬ Pointwise w M :=
  ⟨M_easy, no_scheme w, no_pointwise w⟩

theorem problem19 : ∃ E, Easy E ∧ ¬ SimpleEasy E :=
  ⟨M, separation.1, separation.2.1⟩

theorem negative : ¬ ∀ E, Easy E → SimpleEasy E :=
  fun h => separation.2.1 (h M M_easy)

end Easy19
