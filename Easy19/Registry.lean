import Easy19.Codebook

/- Each non-base name records one output of Ω. We prove exactness
   simultaneously, including when payloads mention other names. -/
namespace Easy19.Registry
open Ty Codebook

variable {A B : Type}

def branch (r j : A) : Option (Ty A) → Branch A
  | none => (none, atom r)
  | some c => (some j, c)

def rules (r : A) (s : A → Option (Ty A)) : Rules A where
  expand j := [branch r j (s j)]
  edge _ _ := False

theorem valid (r : A) (s : A → Option (Ty A)) : Valid .primitive (rules r s) := by
  refine ⟨(fun _ h => by cases h), ?_⟩
  intro a b
  refine ⟨fun h => False.elim h, ?_⟩
  intro h
  obtain ⟨p, _, _, k⟩ := h (branch r b (s b)) (.head _)
  have no : ∀ u v, Primitive (rules r s) u v → False := by
    intro u v
    cases u <;> cases v <;> exact fun e => e
  exact no _ _ k

variable {r : A} {s : A → Option (Ty A)} {r' : B} {s' : B → Option (Ty B)}

structure Hom (r : A) (s : A → Option (Ty A)) (r' : B) (s' : B → Option (Ty B))
    (f : A → B) : Prop where
  root : f r = r'
  spec : ∀ j, s' (f j) = send f (s j)

variable {f : A → B}

theorem expansion (h : Hom r s r' s' f) (j) :
    (arrows ((rules r s).expand j)).map f = arrows ((rules r' s').expand (f j)) := by
  change (arrows [branch r j (s j)]).map f = arrows [branch r' (f j) (s' (f j))]
  rw [h.spec, ← h.root]
  cases s j <;> rfl

theorem order (h : Hom r s r' s' f) {x y} (le : Below (rules r s) x y) :
    Below (rules r' s') (x.map f) (y.map f) := by
  induction le with
  | refl => exact .refl _
  | trans _ _ l k => exact .trans l k
  | idem => exact .idem _
  | left => exact .left _ _
  | right => exact .right _ _
  | mono _ _ l k => exact .mono l k
  | all => exact .all _
  | eta => exact .eta
  | dist => exact .dist _ _ _
  | arrow _ _ l k => exact .arrow l k
  | atomLe e => cases e
  | unfoldAt j => rw [expansion h j]; exact .unfoldAt (f j)
  | foldAt j => rw [expansion h j]; exact .foldAt (f j)

theorem typing (h : Hom r s r' s' f) {Γ Δ t c} (d : Has (rules r s) Γ t c)
    (e : ∀ i, Δ i = (Γ i).map f) : Has (rules r' s') Δ t (c.map f) := by
  induction d generalizing Δ with
  | var i => rw [← e i]; exact .var _
  | top => exact .top
  | intro _ k =>
    refine .intro (k ?_)
    intro i
    cases i with
    | zero => rfl
    | succ i => exact e i
  | elim _ _ l k => exact .elim (l e) (k e)
  | pair _ _ l k => exact .pair (l e) (k e)
  | weaken _ le k => exact .weaken (k e) (order h le)

/-- A finite path through codomains and meets ending at a base name. -/
inductive Falls (s : A → Option (Ty A)) : Ty A → Prop where
  | base {j} : s j = none → Falls s (atom j)
  | active {j c} : s j = some c → Falls s c → Falls s (atom j)
  | out {a b} : Falls s b → Falls s (arr a b)
  | left {a b} : Falls s a → Falls s (meet a b)
  | right {a b} : Falls s b → Falls s (meet a b)

theorem falls_iff (hr : s r = none) (j : A) :
    Falls s (atom j) ↔ Falls s (arrows ((rules r s).expand j)) := by
  change Falls s (atom j) ↔ Falls s (arrows [branch r j (s j)])
  cases e : s j with
  | none => exact ⟨fun _ => .out (.base hr), fun _ => .base e⟩
  | some c =>
    change Falls s (atom j) ↔ Falls s (arr (atom j) c)
    constructor
    · intro h
      cases h with
      | base k => rw [k] at e; cases e
      | active k d => rw [k] at e; cases e; exact .out d
    · intro h
      cases h with | out d => exact .active e d

theorem descent (hr : s r = none) {x y} (le : Below (rules r s) x y) :
    Falls s y → Falls s x := by
  induction le with
  | refl => exact fun d => d
  | trans _ _ l k => exact fun d => l (k d)
  | idem => intro d; cases d <;> assumption
  | left => exact Falls.left
  | right => exact Falls.right
  | mono _ _ l k =>
    intro d
    cases d with
    | left p => exact .left (l p)
    | right p => exact .right (k p)
  | all => intro d; cases d
  | eta => intro d; cases d with | out p => cases p
  | dist =>
    intro d
    cases d with
    | out p =>
      cases p with
      | left q => exact .left (.out q)
      | right q => exact .right (.out q)
  | arrow _ _ _ k => intro d; cases d with | out p => exact .out (k p)
  | atomLe e => cases e
  | unfoldAt j => exact (falls_iff hr j).mpr
  | foldAt j => exact (falls_iff hr j).mp

theorem proper (hr : s r = none) : ¬ Below (rules r s) top (atom r) := by
  intro le
  cases descent hr le (.base hr)

theorem no_base (hr : s r = none)
    (d : Has (rules r s) emptyBasis delta (arr top (atom r))) : False := by
  obtain ⟨p, u, _⟩ := application_generation (lam_inv (valid r s) d)
  have le : Below (rules r s) top (arr p (atom r)) := var_inv u
  exact proper hr (observe_mono (valid r s) p (principal_filter (rules r s) top)
    le True.intro (.refl _))

theorem observe_delta (hr : s r = none) {X} (g : IsFilter (rules r s) X)
    (seed : ∀ j c, s j = some c → X c) (b : Ty A)
    (d : Has (rules r s) emptyBasis delta b) (p)
    (u : Has (rules r s) emptyBasis delta p) : Observe (rules r s) p X b := by
  induction b generalizing p with
  | top => exact True.intro
  | meet a b l k => exact ⟨l (.weaken d (.left _ _)) p u, k (.weaken d (.right _ _)) p u⟩
  | atom j =>
    have m := d.weaken (.unfoldAt j)
    change Has _ _ _ (arrows [branch r j (s j)]) at m
    intro q mem
    change q ∈ [branch r j (s j)] at mem
    cases e : s j with
    | none =>
      rw [e] at m
      exact False.elim (no_base hr m)
    | some c =>
      rw [e] at mem
      cases mem with
      | head => exact fun _ => seed j c e
      | tail _ z => cases z
  | arr a b l _ =>
    intro incl
    have da : Has (rules r s) emptyBasis delta a := .weaken u incl
    obtain ⟨q, t, y⟩ := application_generation (lam_inv (valid r s) d)
    exact observe_mono (valid r s) a g (var_inv t) (l da a da) (var_inv y)

theorem exact_omega (hr : s r = none) {X : Ty A → Prop}
    (listed : ∀ j c, s j = some c → X c) (full : ∀ c, X c → ∃ j, s j = some c) (c) :
    Has (rules r s) emptyBasis omega c ↔ Gen (rules r s) X c := by
  constructor
  · intro h
    obtain ⟨p, t, d⟩ := application_generation h
    exact observe_delta hr (gen_filter _ X) (fun j b e => .seed (listed j b e))
      (arr p c) t p d (.refl _)
  · intro h
    induction h with
    | all => exact .top
    | @seed c h =>
      obtain ⟨j,e⟩ := full _ h
      have k : arrows ((rules r s).expand j) = arr (atom j) c := by
        change arrows [branch r j (s j)] = _
        rw [e]
        rfl
      have out := Below.unfoldAt (R := rules r s) j
      have back := Below.foldAt (R := rules r s) j
      rw [k] at out back
      exact omega_arrow out back _
    | meet _ _ l k => exact .pair l k
    | up _ le k => exact .weaken k le

end Easy19.Registry
