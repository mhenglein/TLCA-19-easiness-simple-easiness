import Easy19.Registry

/- Construct a countable solution to a uniformly specified request.
   Use the union of justified presentations. The only data we extract
   from the union are canonical labels, never representatives. -/
namespace Easy19.Registry
open Ty Codebook

variable {P : Tm → Prop}

def attach (t : Ty Tm) (h : ∃ u : Ty (Subtype P), u.map Subtype.val = t) :
    {u : Ty (Subtype P) // u.map Subtype.val = t} := by
  cases t with
  | top => exact ⟨top,rfl⟩
  | atom i =>
    have p : P i := by
      obtain ⟨u,k⟩ := h
      cases u with
      | atom j =>
        have e : j.val = i := Ty.atom.inj k
        rw [← e]
        exact j.property
      | _ => cases k
    exact ⟨atom ⟨i,p⟩,rfl⟩
  | meet x y =>
    have both : (∃ u : Ty (Subtype P), u.map Subtype.val = x) ∧
        (∃ u : Ty (Subtype P), u.map Subtype.val = y) := by
      obtain ⟨u,e⟩ := h
      cases u with
      | meet a b => exact ⟨⟨a,(Ty.meet.inj e).1⟩,⟨b,(Ty.meet.inj e).2⟩⟩
      | _ => cases e
    exact ⟨meet (attach x both.1).val (attach y both.2).val,
      pairEq meet (attach x both.1).property (attach y both.2).property⟩
  | arr x y =>
    have both : (∃ u : Ty (Subtype P), u.map Subtype.val = x) ∧
        (∃ u : Ty (Subtype P), u.map Subtype.val = y) := by
      obtain ⟨u,e⟩ := h
      cases u with
      | arr a b => exact ⟨⟨a,(Ty.arr.inj e).1⟩,⟨b,(Ty.arr.inj e).2⟩⟩
      | _ => cases e
    exact ⟨arr (attach x both.1).val (attach y both.2).val,
      pairEq arr (attach x both.1).property (attach y both.2).property⟩

def liftOption (x) (h : ∃ u : Option (Ty (Subtype P)), send Subtype.val u = x) :
    {u : Option (Ty (Subtype P)) // send Subtype.val u = x} := by
  cases x with
  | none => exact ⟨none,rfl⟩
  | some t =>
    have z : ∃ u : Ty (Subtype P), u.map Subtype.val = t := by
      obtain ⟨u,k⟩ := h
      cases u with
      | none => cases k
      | some w => exact ⟨w,Option.some.inj k⟩
    exact ⟨some (attach t z).val,congrArg some (attach t z).property⟩

/-- Requests must persist under a map respecting the base and every entry.
    There is no effectiveness, continuity or countable choice premise. -/
structure Request where
  ask : {A : Type} → A → (A → Option (Ty A)) → Ty A → Prop
  preserve : ∀ {A B : Type} {r : A} {s : A → Option (Ty A)} {r' : B}
    {s' : B → Option (Ty B)} {f : A → B}, Hom r s r' s' f →
      ∀ {c}, ask r s c → ask r' s' (c.map f)

structure Piece (W : Request) where
  Name : Type
  base : Name
  spec : Name → Option (Ty Name)
  noneAt : spec base = none
  label : Name → Tm
  code : ∀ j, label j = pack (send label (spec j))
  justified : ∀ j c, spec j = some c → W.ask base spec c

def emptyPiece (W : Request) : Piece W where
  Name := Unit
  base := ()
  spec _ := none
  noneAt := rfl
  label _ := .var 0
  code _ := rfl
  justified _ _ h := by cases h

def Live (W : Request) (t : Tm) : Prop :=
  ∃ (D : Piece W) (j : D.Name), D.label j = t

abbrev Name (W : Request) := {t : Tm // Live W t}

def root (W : Request) : Name W := ⟨.var 0,emptyPiece W,(),rfl⟩

variable {W : Request}

def embed (D : Piece W) (j : D.Name) : Name W := ⟨D.label j,D,j,rfl⟩

theorem embed_root (D : Piece W) : embed D D.base = root W := by
  apply Subtype.ext
  change D.label D.base = Tm.var 0
  rw [D.code D.base, D.noneAt]
  rfl

theorem codes (D : Piece W) (j : D.Name) :
    send Subtype.val (send (embed D) (D.spec j)) = unpack (embed D j).val := by
  rw [composed]
  change send D.label (D.spec j) = unpack (D.label j)
  exact (restore_option _).symm.trans (congrArg unpack (D.code j).symm)

theorem represented (t : Name W) :
    ∃ u : Option (Ty (Name W)), send Subtype.val u = unpack t.val := by
  obtain ⟨D,j,e⟩ := t.property
  exact ⟨send (embed D) (D.spec j), (codes D j).trans (congrArg unpack e)⟩

def assembly (W : Request) (t : Name W) : Option (Ty (Name W)) :=
  (liftOption _ (represented t)).val

theorem packed (t : Name W) : send Subtype.val (assembly W t) = unpack t.val :=
  (liftOption _ (represented t)).property

theorem assemble_embed (D : Piece W) (j : D.Name) :
    assembly W (embed D j) = send (embed D) (D.spec j) :=
  send_injective (f := Subtype.val) (fun _ _ e => Subtype.ext e)
    ((packed _).trans (codes D j).symm)

theorem root_none (W : Request) : assembly W (root W) = none :=
  assemble_embed (emptyPiece W) ()

theorem morphism (D : Piece W) :
    Hom D.base D.spec (root W) (assembly W) (embed D) :=
  ⟨embed_root D,assemble_embed D⟩

theorem from_piece (t : Name W) :
    ∃ (D : Piece W) (j : D.Name), embed D j = t := by
  obtain ⟨D,j,e⟩ := t.property
  exact ⟨D,j,Subtype.ext e⟩

theorem justified (t : Name W) (c) (e : assembly W t = some c) :
    W.ask (root W) (assembly W) c := by
  obtain ⟨D,j,rfl⟩ := from_piece t
  rw [assemble_embed] at e
  cases h : D.spec j with
  | none => rw [h] at e; cases e
  | some b =>
    rw [h] at e
    have k : b.map (embed D) = c := Option.some.inj e
    rw [← k]
    exact W.preserve (morphism D) (D.justified j b h)

def whole (W : Request) : Piece W where
  Name := Name W
  base := root W
  spec := assembly W
  noneAt := root_none W
  label := Subtype.val
  code t := by
    obtain ⟨D,j,rfl⟩ := from_piece t
    rw [assemble_embed, composed]
    exact D.code j
  justified := justified

def enlarge (D : Piece W) (c : Ty D.Name) : Option D.Name → Option (Ty (Option D.Name))
  | none => some (c.map some)
  | some j => send some (D.spec j)

theorem includeOld (D : Piece W) (c) :
    Hom D.base D.spec (some D.base) (enlarge D c) some := ⟨rfl,fun _ => rfl⟩

def longer (D : Piece W) (c : Ty D.Name) : Option D.Name → Tm
  | none => pack (some (c.map D.label))
  | some j => D.label j

def add (D : Piece W) (c : Ty D.Name) (k : W.ask D.base D.spec c) : Piece W where
  Name := Option D.Name
  base := some D.base
  spec := enlarge D c
  noneAt := by
    change send some (D.spec D.base) = none
    rw [D.noneAt]
    rfl
  label := longer D c
  code j := by
    cases j with
    | none =>
      change pack (some (c.map D.label)) =
        pack (some ((c.map some).map (longer D c)))
      rw [composition]
      rfl
    | some j =>
      change D.label j = pack (send (longer D c) (send some (D.spec j)))
      rw [composed]
      exact D.code j
  justified j b e := by
    cases j with
    | none =>
      have eq : c.map some = b := Option.some.inj e
      rw [← eq]
      exact W.preserve (includeOld D c) k
    | some j =>
      change send some (D.spec j) = some b at e
      cases h : D.spec j with
      | none => rw [h] at e; cases e
      | some x =>
        rw [h] at e
        have eq : x.map some = b := Option.some.inj e
        rw [← eq]
        exact W.preserve (includeOld D c) (D.justified j x h)

theorem full (c : Ty (Name W)) (h : W.ask (root W) (assembly W) c) :
    ∃ j, assembly W j = some c := by
  let t := embed (add (whole W) c h) none
  refine ⟨t, send_injective (f := Subtype.val) (fun _ _ e => Subtype.ext e) ?_⟩
  exact (packed t).trans (restore_option (some (c.map Subtype.val)))

theorem countable (W : Request) : ∃ f : Name W → Nat, ∀ a b, f a = f b → a = b :=
  ⟨fun t => index t.val,fun a b e => Subtype.ext (index_inj a.val b.val e)⟩

def system (W : Request) : EITT .primitive where
  Name := Name W
  countable := countable W
  rules := rules (root W) (assembly W)
  valid := valid _ _

theorem realization (W : Request) (c : Ty (Name W)) :
    Has (system W).rules emptyBasis omega c ↔
      Gen (system W).rules (W.ask (root W) (assembly W)) c :=
  exact_omega (root_none W) justified full c

end Easy19.Registry
