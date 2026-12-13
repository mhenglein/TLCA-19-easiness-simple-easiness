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

/-- One expansion a ~ a → c gives Δ the type a and Ω the type c. -/
theorem delta_atom {A : Type} {R : Rules A} {a c}
    (out : Below R a (arr a c)) (back : Below R (arr a c) a)
    (Γ : Basis A) : Has R Γ delta a := by
  have v : Has R (push a Γ) (.var 0) a := .var 0
  exact .weaken (.intro (.elim (.weaken v out) v)) back

theorem omega_arrow {A : Type} {R : Rules A} {a c}
    (out : Below R a (arr a c)) (back : Below R (arr a c) a)
    (Γ : Basis A) : Has R Γ omega c :=
  let d := delta_atom out back Γ
  .elim (.weaken d out) d

namespace Test

/-- One local test works for any head with the certified bound and the forced arrow. -/
theorem block {W T r H} (k : Certificate (W := W) T r) (w : Version)
    (e : ∀ ρ, Eval T ρ H k.h)
    (ty : ∀ (U : EITT w) (i : Unit → U.Name),
      Below U.rules (a.map i) ((arr a r).map i) →
      Below U.rules ((arr a r).map i) (a.map i) →
      ∀ Γ, Has U.rules Γ H ((arr a b).map i)) :
    ¬ CanExtend (singleTheory w r) (fixTerm H) a := by
  apply obstruction (singleTheory w r) a b _ (old_gap k e)
  intro U i cons
  exact fixed_forces (ty U i ((cons.2 a (arr a r)).mp (.unfoldAt ()))
    ((cons.2 (arr a r) a).mp (.foldAt ())))

theorem impossible (w : Version) : ¬ CanExtend (base w) M a :=
  block first w (eval_omega first) (fun _ _ out back => omega_arrow out back)

theorem Unary.impossible (w : Version) (P : Tm) :
    ¬ CanExtend (singleTheory w b) (fixTerm (.app omega P)) a := by
  apply block Unary.cert w (Unary.head P)
  intro U i out back Γ
  have h : Has U.rules Γ (.app omega P) (a.map i) :=
    .elim (omega_arrow out back Γ) .top
  exact .weaken h out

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
