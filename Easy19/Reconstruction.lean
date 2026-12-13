import Easy19.Congruence
import Easy19.Comparison

/- Conditional reconstruction of Carraro and Salibra, Theorem 8.3.
   This module is independent of the direct proof's conclusion: the product
   hypotheses below are required arguments. None is a declaration of an axiom. -/
namespace Easy19.Reconstruction
open Tm

/-- A simple quotation for specifying a recognizer on syntax codes.
    The natural constructors are λz s.z and λz s.s n. The three syntax
    constructors select one of three handlers, passing encoded children. -/
def number : Nat → Tm
  | 0 => lam (lam (var 1))
  | n+1 => lam (lam (app (var 0) (number n)))

def quoteTerm : Tm → Tm
  | var i => lam (lam (lam (app (var 2) (number i))))
  | app p q => lam (lam (lam (app (app (var 1) (quoteTerm p)) (quoteTerm q))))
  | lam p => lam (lam (lam (app (var 0) (quoteTerm p))))

/-- Relative to closed syntax. An acceptor for the complement returns I. -/
def CoRE (X : Tm → Prop) :=
  ∃ p, Closed p ∧ ∀ t, Closed t → (X t ↔ ¬ Beta (app p (quoteTerm t)) I)

def Saturated (X : Tm → Prop) :=
  ∀ t u, Closed t → Closed u → Beta t u → X t → X u

def InhabitedClosed (X : Tm → Prop) := ∃ t, Closed t ∧ X t
def Both (X Y : Tm → Prop) (t : Tm) := X t ∧ Y t

/-- External Theorem 3.1, stated as a hypothesis on closed terms. -/
def Visser :=
  ∀ X Y, CoRE X → CoRE Y → Saturated X → Saturated Y →
    InhabitedClosed X → InhabitedClosed Y →
    InhabitedClosed (Both X Y) ∧ CoRE (Both X Y)

abbrev Components := Nat → Tm → Nat → Prop

/-- X consists of closed terms below I in every component. -/
def X (P : Components) (t : Tm) :=
  Closed t ∧ ∀ j k, P j t k → P j I k

/-- Three product inputs. The last clause isolates precisely the finite
    trace and map-back property used for comparisons with the identity. -/
structure ProductInputs (w : Version) (P : Components) : Prop where
  beta : ∀ t u, Closed t → Closed u → Beta t u → ∀ j k, P j u k → P j t k
  effective : CoRE (X P)
  trace : ∀ (T : EITT w) t c, Closed t → Has T.rules emptyBasis t c →
    ∃ j k, P j t k ∧ (P j I k → Has T.rules emptyBasis I c)

variable {P : Components} {w : Version}

theorem transfer (p : ProductInputs w P) (t) (h : X P t) : UnderIdentity w t := by
  intro T c hc
  obtain ⟨j, k, occurs, back⟩ := p.trace T t c h.1 hc
  exact back (h.2 j k occurs)

theorem product_saturated (p : ProductInputs w P) : Saturated (X P) :=
  fun t u ct cu e h => ⟨cu, fun j k l => h.2 j k (p.beta t u ct cu e j k l)⟩

/-- The paper's last step. The model-identification theorem is an input.
    Here nontriviality is witnessed by one type above which top does not lie. -/
def CanIdentifyK (w : Version) (t : Tm) :=
  ∃ (T : EITT w) (b : Ty T.Name), (¬ Below T.rules .top b) ∧
    ∀ c, Has T.rules emptyBasis K c ↔ Has T.rules emptyBasis t c

theorem original_last_step {t} (p : ProductInputs w P) (h : X P t) :
    ¬ CanIdentifyK w t := by
  rintro ⟨T, b, ne, e⟩
  exact ne (K_below_I_trivial T.valid (fun c hc => transfer p t h T c ((e c).mp hc)) b)

/-- Conditional product result. The shortened ending avoids assuming
    Alessi and Lusin's model-identification theorem or Böhm separation. -/
theorem conditional (p : ProductInputs w P) (visser : Visser) (easyCodes : CoRE Easy) :
    InhabitedClosed (Both Easy (X P)) ∧ CoRE (Both Easy (X P)) ∧
    (∀ t, Both Easy (X P) t → Easy t ∧ ¬ Pointwise w t ∧ ¬ CanIdentifyK w t) ∧ ¬ X P M := by
  have sat : Saturated Easy := fun _ _ _ hu e h => easy_beta hu e h
  have ci : Closed I := Nat.zero_lt_succ _
  obtain ⟨n,c⟩ := visser Easy (X P) easyCodes p.effective sat (product_saturated p)
    ⟨omega, omega_closed, omega_easy⟩ ⟨I, ci, ci, fun _ _ h => h⟩
  exact ⟨n, c, fun t h => ⟨h.1, under_identity_not_simple (transfer p t h.2),
    original_last_step p h.2⟩, Comparison.outside_product (transfer p)⟩

end Easy19.Reconstruction
