import Easy19.Filters

/- A direct arrow test for the order in the published argument. -/
namespace Easy19
open Ty
variable {A : Type} {R : Rules A} {X : Ty A → Prop}

def Accept (R : Rules A) (p : Ty A) (X : Ty A → Prop) (q : Branch A) :=
  Below R p (constTy q.1) → X q.2

/-- Test a type by applying it to the principal argument ↑p.
    For each applicable arrow, its output must belong to X. -/
def Observe (R : Rules A) (p : Ty A) (X : Ty A → Prop) : Ty A → Prop
  | top => True
  | atom i => ∀ q, q ∈ R.expand i → Accept R p X q
  | arr a b => Below R p a → X b
  | meet a b => Observe R p X a ∧ Observe R p X b

theorem observe_arrows (p : Ty A) (l : List (Branch A)) :
    Observe R p X (arrows l) ↔ ∀ q, q ∈ l → Accept R p X q := by
  induction l with
  | nil => exact ⟨(fun _ _ h => by cases h), fun _ => True.intro⟩
  | cons q l ih =>
    cases q with
    | mk i b =>
      cases l with
      | nil =>
        constructor
        · intro h r hr
          cases hr with
          | head => exact h
          | tail _ h => cases h
        · exact fun k => k _ (.head _)
      | cons r l =>
        constructor
        · intro h s hs
          cases hs with
          | head => exact h.1
          | tail _ hs => exact ih.mp h.2 s hs
        · intro h
          exact ⟨h _ (.head _), ih.mpr (fun _ hs => h _ (.tail _ hs))⟩

theorem primitive_below {a b} (h : Primitive R a b) : Below R a b := by
  cases a with
  | atom i =>
    cases b with
    | atom j => exact .atomLe h
    | _ => exact False.elim h
  | _ => exact False.elim h

theorem match_branch {w} (v : Valid w R) {i j} (e : R.edge i j) :
    ∀ q, q ∈ R.expand j → ∃ r, r ∈ R.expand i ∧
      Below R (constTy q.1) (constTy r.1) ∧ Below R r.2 q.2 := by
  cases w with
  | primitive =>
    intro q h
    obtain ⟨r, m, l, k⟩ := (v.2 i j).mp e q h
    exact ⟨r, m, primitive_below l, primitive_below k⟩
  | derived => exact (v.2 i j).mp e

theorem observe_mono {w} (v : Valid w R) (p : Ty A) (f : IsFilter R X)
    {c e} (le : Below R c e) : Observe R p X c → Observe R p X e := by
  induction le with
  | refl => exact fun h => h
  | trans _ _ l r => exact fun h => r (l h)
  | idem => exact fun h => ⟨h,h⟩
  | left => exact fun h => h.1
  | right => exact fun h => h.2
  | mono _ _ l r => exact fun h => ⟨l h.1, r h.2⟩
  | all => exact fun _ => True.intro
  | eta => exact fun _ _ => f.all
  | dist => exact fun h k => f.meet (h.1 k) (h.2 k)
  | arrow l r _ _ => exact fun h k => f.up (h (.trans k l)) r
  | atomLe e =>
    intro h q m l
    obtain ⟨r, n, i, j⟩ := match_branch v e q m
    exact f.up (h r n (.trans l i)) j
  | unfoldAt => exact (observe_arrows p _).mpr
  | foldAt => exact (observe_arrows p _).mp

theorem lam_observe {w} (v : Valid w R) {Γ t c} (h : Has R Γ (.lam t) c) (p) :
    Observe R p (Has R (push p Γ) t) c := by
  generalize he : Tm.lam t = s at h
  induction h with
  | var => cases he
  | top => exact True.intro
  | intro d =>
    cases he
    intro l
    apply d.basis
    intro i
    cases i with
    | zero => exact l
    | succ => exact .refl _
  | elim => cases he
  | pair _ _ l r => exact ⟨l he,r he⟩
  | weaken _ e k => exact observe_mono v p (type_filter _ _ _) e (k he)

theorem lam_inv {w} (v : Valid w R) {Γ t p q} (h : Has R Γ (.lam t) (arr p q)) :
    Has R (push p Γ) t q := lam_observe v h p (.refl _)

theorem var_inv {Γ i c} (h : Has R Γ (.var i) c) : Below R (Γ i) c := h.denote

theorem identity_inv {w} (v : Valid w R) {p q} (h : Has R emptyBasis I (arr p q)) :
    Below R p q := var_inv (lam_inv v h)

/-- There is no need to separate arbitrary normal forms. This special
    instance also avoids any appeal to model existence or Böhm's theorem. -/
theorem K_below_I_trivial {w} (v : Valid w R)
    (h : ∀ c, Has R emptyBasis K c → Has R emptyBasis I c) (b : Ty A) :
    Below R top b := by
  have grow (p : Ty A) : Below R p (arr top p) :=
    identity_inv v (h (arr p (arr top p)) (.intro (.intro (.var 1))))
  let q := arr top b
  let p := arr q b
  have reflect : Below R top q → Below R top b :=
    fun le => observe_mono v top (principal_filter R top) le True.intro (.refl _)
  have allp : Below R top p :=
    observe_mono v top (principal_filter R top) (grow p) reflect (.refl _)
  exact observe_mono v q (principal_filter R top) allp True.intro (.refl _)

def UnderIdentity (w : Version) (t : Tm) :=
  ∀ (T : EITT w) c, Has T.rules emptyBasis t c → Has T.rules emptyBasis I c

/-- Shorter conclusion to the product argument. Once the universal bound
    is known, a single old type suffices. -/
theorem under_identity_not_simple {w t} (h : UnderIdentity w t) : ¬ Pointwise w t := by
  intro s
  obtain ⟨U,i,cons,e⟩ := s.2.2 (Test.base w) Test.b
  have typed := (e (Test.b.map i)).mpr ⟨top, .top, .right _ _⟩
  have le : Below U.rules top (Test.a.map i) := identity_inv U.valid (h U _ typed)
  have old := (cons.2 top Test.a).mpr le
  exact Test.sound_below Test.first (w := w) old .m True.intro

end Easy19
