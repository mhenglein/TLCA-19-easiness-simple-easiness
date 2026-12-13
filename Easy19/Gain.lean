import Easy19.Fresh

namespace Easy19.Fresh
open Ty
variable {A B : Type} {R : Rules A} {c : Ty A}

theorem mem_image {f : A → B} {x : A} {l : List A} (h : x ∈ l) : f x ∈ l.map f := by
  induction h with
  | head => exact .head _
  | tail _ _ ih => exact .tail _ ih

theorem from_image {f : A → B} {y : B} {l : List A} (h : y ∈ l.map f) :
    ∃ x, x ∈ l ∧ y = f x := by
  induction l with
  | nil => cases h
  | cons a l ih =>
    cases h with
    | head => exact ⟨a,.head _,rfl⟩
    | tail _ k =>
      obtain ⟨x, m, e⟩ := ih k
      exact ⟨x,.tail _ m,e⟩

theorem new_countable {w} (T : EITT w) : ∃ f : Option T.Name → Nat,
    ∀ i j, f i = f j → i = j := by
  obtain ⟨f, inj⟩ := T.countable
  refine ⟨fun i => match i with | none => 0 | some a => (f a).succ, ?_⟩
  intro i j h
  cases i <;> cases j
  · rfl
  · cases h
  · cases h
  · exact congrArg some (inj _ _ (Nat.succ.inj h))

theorem new_nonempty (nonempty : ∀ a, R.expand a ≠ []) :
    ∀ i, (extend R c).expand i ≠ [] := by
  intro i
  cases i with
  | none => intro e; cases e
  | some a =>
    change (R.expand a).map (liftB some) ≠ []
    cases h : R.expand a with
    | nil => exact False.elim (nonempty a h)
    | cons => intro e; cases e

theorem prim_map (a b : Ty A) :
    Primitive R a b ↔ Primitive (extend R c) (a.map some) (b.map some) := by
  cases a <;> cases b <;> exact Iff.rfl

theorem prim_dom (q p : Branch A) :
    Primitive R (constTy q.1) (constTy p.1) ↔
    Primitive (extend R c) (constTy (liftB some q).1) (constTy (liftB some p).1) := by
  change _ ↔ Primitive _ (constTy (q.1.map some)) (constTy (p.1.map some))
  rw [map_const, map_const]
  exact prim_map _ _

theorem no_left (x : Option (Option A)) :
    ¬ Primitive (extend R c) (atom none) (constTy x) := by
  intro h
  cases x <;> exact h

theorem no_right (x : Option (Option A)) :
    ¬ Primitive (extend R c) (constTy x) (atom none) := by
  intro h
  cases x with
  | none => exact h
  | some i => cases i <;> exact h

theorem new_valid (h : Valid .primitive R) : Valid .primitive (extend R c) := by
  refine ⟨new_nonempty h.1, ?_⟩
  intro i j
  cases i with
  | none =>
    constructor
    · intro e; exact False.elim e
    · intro k
      have ne := new_nonempty (c := c) h.1 j
      obtain ⟨q, m⟩ : ∃ q, q ∈ (extend R c).expand j := by
        cases e : (extend R c).expand j with
        | nil => exact False.elim (ne e)
        | cons q l => exact ⟨q, .head _⟩
      obtain ⟨p, hp, le, _⟩ := k q m
      change p ∈ [(some none, c.map some)] at hp
      cases hp with
      | head => exact no_right (R := R) (c := c) q.1 le
      | tail _ l => cases l
  | some i =>
    cases j with
    | none =>
      constructor
      · intro e; exact False.elim e
      · intro k
        obtain ⟨p, _, le, _⟩ := k (some none, c.map some) (.head _)
        exact no_left (R := R) (c := c) p.1 le
    | some j =>
      constructor
      · intro e q mq
        obtain ⟨q', n, rfl⟩ := from_image (l := R.expand j) (f := liftB some) mq
        obtain ⟨p, m, l, r⟩ := (h.2 i j).mp e q' n
        exact ⟨liftB some p, mem_image m, (prim_dom _ _).mp l, (prim_map _ _).mp r⟩
      · intro k
        apply (h.2 i j).mpr
        intro q n
        obtain ⟨p, m, l, r⟩ := k (liftB some q) (mem_image n)
        obtain ⟨p', m', rfl⟩ := from_image (l := R.expand i) (f := liftB some) m
        exact ⟨p', m', (prim_dom (c := c) _ _).mpr l, (prim_map (c := c) _ _).mpr r⟩

/-- A matched branch gives a derivable inequality. -/
def Matches (R : Rules A) (i j : A) :=
  ∀ q, q ∈ R.expand j → ∃ p, p ∈ R.expand i ∧
    Below R (constTy q.1) (constTy p.1) ∧ Below R p.2 q.2

theorem branch_le {l : List (Branch A)} {p} (m : p ∈ l) :
    Below R (arrows l) (arr (constTy p.1) p.2) := by
  induction l with
  | nil => cases m
  | cons q l ih =>
    cases q with
    | mk i b =>
      cases l with
      | nil => cases m with
        | head => exact .refl _
        | tail _ h => cases h
      | cons q l => cases m with
        | head => exact .left _ _
        | tail _ h => exact .trans (.right _ _) (ih h)

theorem le_branches {l : List (Branch A)} {x}
    (h : ∀ p, p ∈ l → Below R x (arr (constTy p.1) p.2)) : Below R x (arrows l) := by
  induction l with
  | nil => exact .all _
  | cons q l ih =>
    cases q with
    | mk i b =>
      have first := h _ (.head _)
      cases l with
      | nil => exact first
      | cons q l =>
        exact .trans (.idem _) (.mono first (ih (fun _ m => h _ (.tail _ m))))

theorem matched {i j} (m : Matches R i j) : Below R (atom i) (atom j) := by
  apply Below.trans (.unfoldAt i)
  apply Below.trans _ (.foldAt j)
  apply le_branches
  intro q n
  obtain ⟨p, k, l, r⟩ := m q n
  exact .trans (branch_le k) (.arrow l r)

/-- In the generated-preorder reading, list all matching edges. These are
    already provable, so the resulting preorder is unchanged. -/
def saturate (R : Rules A) : Rules A := ⟨R.expand, Matches R⟩

theorem rederive {S : Rules A} (eq : R.expand = S.expand)
    (edge : ∀ i j, R.edge i j → Below S (atom i) (atom j))
    {x y} (h : Below R x y) : Below S x y := by
  induction h with
  | refl => exact .refl _
  | trans _ _ l r => exact .trans l r
  | idem => exact .idem _
  | left => exact .left _ _
  | right => exact .right _ _
  | mono _ _ l r => exact .mono l r
  | all => exact .all _
  | eta => exact .eta
  | dist => exact .dist _ _ _
  | arrow _ _ l r => exact .arrow l r
  | atomLe e => exact edge _ _ e
  | unfoldAt i => rw [eq]; exact .unfoldAt _
  | foldAt i => rw [eq]; exact .foldAt _

theorem same_order (h : ∀ i j, R.edge i j → Matches R i j) (x y : Ty A) :
    Below R x y ↔ Below (saturate R) x y :=
  ⟨rederive (R := R) (S := saturate R) rfl (fun i j e => .atomLe (h i j e)),
    rederive (R := saturate R) (S := R) rfl (fun _ _ => matched)⟩

theorem sat_valid (ne : ∀ i, R.expand i ≠ [])
    (h : ∀ i j, R.edge i j → Matches R i j) : Valid .derived (saturate R) := by
  refine ⟨ne, ?_⟩
  intro i j
  constructor
  · intro e q m
    obtain ⟨p, n, l, r⟩ := e q m
    exact ⟨p,n,(same_order h _ _).mp l,(same_order h _ _).mp r⟩
  · intro e q m
    obtain ⟨p, n, l, r⟩ := e q m
    exact ⟨p,n,(same_order h _ _).mpr l,(same_order h _ _).mpr r⟩

theorem new_match (h : Valid .derived R) :
    ∀ i j, (extend R c).edge i j → Matches (extend R c) i j := by
  intro i j e
  cases i with
  | none => exact False.elim e
  | some i =>
    cases j with
    | none => exact False.elim e
    | some j =>
      intro q m
      obtain ⟨q', n, rfl⟩ := from_image (l := R.expand j) (f := liftB some) m
      obtain ⟨p, k, l, r⟩ := (h.2 i j).mp e q' n
      refine ⟨liftB some p, mem_image k, ?_, preserve r⟩
      change Below _ (constTy (q'.1.map some)) (constTy (p.1.map some))
      rw [map_const, map_const]
      exact preserve l

theorem give_omega {w} (T : EITT w) (c : Ty T.Name) : CanType T omega c := by
  cases w with
  | primitive =>
    let U : EITT .primitive := ⟨_, new_countable T, extend T.rules c, new_valid T.valid⟩
    exact ⟨U, some, conservative _ _, omega_arrow (a := atom none) (.unfoldAt none) (.foldAt none) _⟩
  | derived =>
    have h := new_match (c := c) T.valid
    let U : EITT .derived := ⟨_, new_countable T, saturate (extend T.rules c),
      sat_valid (new_nonempty T.valid.1) h⟩
    refine ⟨U, some, ⟨fun _ _ e => Option.some.inj e, ?_⟩,
      omega_arrow (a := atom none) (.unfoldAt none) (.foldAt none) _⟩
    intro a b
    exact ((conservative T.rules c).2 a b).trans (same_order h _ _)

theorem give_M {w} (T : EITT w) (c : Ty T.Name) : CanType T M c := by
  obtain ⟨U, i, co, h⟩ := give_omega T (arr top c)
  exact ⟨U, i, co, M_typed h⟩

/-- Arbitrary type gain survives the diagonal. Exact gain fails. -/
theorem stronger (w : Version) :
    Easy M ∧ (∀ (T : EITT w) c, CanType T M c) ∧ ¬ FilterSimple w M :=
  ⟨M_easy, give_M, (semantic_separation w).2⟩

end Easy19.Fresh
