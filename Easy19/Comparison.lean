import Easy19.Observation

/- Compare the direct witness with the universal inequality obtained
   from the product in Carraro and Salibra, Lemma 8.1. -/
namespace Easy19
open Ty

theorem M_typed {A : Type} {R : Rules A} {c : Ty A}
    (h : Has R emptyBasis omega (arr top c)) : Has R emptyBasis M c := by
  have body : Has R (push top emptyBasis) omega (arr top c) :=
    h.basis (fun _ => .all _)
  exact .elim (.intro (.elim body (.top (t := xx))) (a := top)) .top

/-- A weaker request only asks for the requested type in a conservative
    extension, with no upper bound on other acquired typings. -/
def CanType {v} (T : EITT v) (t : Tm) (c : Ty T.Name) :=
  ∃ (U : EITT v) (i : T.Name → U.Name),
    Conservative T.rules U.rules i ∧ Has U.rules emptyBasis t (c.map i)

namespace Comparison
open Test

/-- The second theory uses a ~ a → (top → b), where b = top → a.
    Its job is to distinguish M from I, not to refute exactness. -/
def second (w : Version) := singleTheory w (arr top b)

theorem typed (w : Version) : Has (second w).rules emptyBasis M b :=
  M_typed (omega_arrow (a := a) (.unfoldAt ()) (.foldAt ()) _)

/-- A preorder invariant only. Ignore arrow domains and test codomains. -/
def wide : Ty Unit → Prop
  | top => True
  | atom _ => False
  | meet c e => wide c ∧ wide e
  | arr _ e => wide e

theorem wide_up {w c e} (h : Below (singleRules w (arr top b)) c e) :
    wide c → wide e := by
  induction h with
  | refl | eta | dist | atomLe | unfoldAt | foldAt => exact fun h => h
  | trans _ _ l r => exact fun h => r (l h)
  | idem => exact fun h => ⟨h,h⟩
  | left => exact fun h => h.1
  | right => exact fun h => h.2
  | mono _ _ l r => exact fun h => ⟨l h.1, r h.2⟩
  | all => exact fun _ => True.intro
  | arrow _ _ _ r => exact r

theorem rejected (w : Version) : ¬ Has (second w).rules emptyBasis I b := by
  intro h
  have le : Below (singleRules w (arr top b)) top a := identity_inv (second w).valid h
  exact wide_up le True.intro

theorem outside_bound (w : Version) : ¬ UnderIdentity w M :=
  fun h => rejected w (h (second w) b (typed w))

theorem outside_product {w : Version} {X : Tm → Prop}
    (transfer : ∀ t, X t → UnderIdentity w t) : ¬ X M :=
  fun h => outside_bound w (transfer M h)

end Comparison
end Easy19
