import Easy19.Observation

/- Compare the direct witness with the universal inequality obtained
   from the product in Carraro and Salibra, Lemma 8.1. -/
namespace Easy19
open Ty

theorem fix_typed {A : Type} {R : Rules A} {c : Ty A} {H : Tm}
    (h : Has R emptyBasis H (arr top c)) : Has R emptyBasis (fixTerm H) c := by
  have body : Has R (push top emptyBasis) H (arr top c) :=
    h.basis (fun _ => .all _)
  exact .elim (.intro (.elim body (.top (t := xx))) (a := top)) .top

theorem M_typed {A : Type} {R : Rules A} {c : Ty A}
    (h : Has R emptyBasis omega (arr top c)) : Has R emptyBasis M c := fix_typed h

/-- A weaker request only asks for the requested type in a conservative
    extension, with no upper bound on other acquired typings. -/
def CanType {v} (T : EITT v) (t : Tm) (c : Ty T.Name) :=
  ∃ (U : EITT v) (i : T.Name → U.Name),
    Conservative T.rules U.rules i ∧ Has U.rules emptyBasis t (c.map i)

namespace Comparison
open Test

/-- The unary test itself separates M from I, even in every conservative extension. -/
def second (w : Version) := singleTheory w b

theorem survives {w} (U : EITT w) (i : Unit → U.Name)
    (cons : Conservative (second w).rules U.rules i) :
    Has U.rules emptyBasis M (a.map i) ∧ ¬ Has U.rules emptyBasis I (a.map i) := by
  have out := (cons.2 a (arr a b)).mp (.unfoldAt ())
  have back := (cons.2 (arr a b) a).mp (.foldAt ())
  refine ⟨M_typed (omega_arrow out back _), ?_⟩
  intro id
  have bad := (cons.2 a b).mpr (identity_inv U.valid (.weaken id out))
  exact Unary.cert.reject (sound_below Unary.cert bad Unary.cert.d Unary.cert.accept)

theorem outside_bound (w : Version) : ¬ UnderIdentity w M := by
  have m : Has (second w).rules emptyBasis M a :=
    M_typed (omega_arrow (a := a) (.unfoldAt ()) (.foldAt ()) _)
  intro h
  have bad := identity_inv (p := a) (q := b) (second w).valid
    (.weaken (h (second w) a m) (.unfoldAt ()))
  exact Unary.cert.reject (sound_below Unary.cert bad Unary.cert.d Unary.cert.accept)

theorem outside_product {w : Version} {X : Tm → Prop}
    (transfer : ∀ t, X t → UnderIdentity w t) : ¬ X M :=
  fun h => outside_bound w (transfer M h)

end Comparison
end Easy19
