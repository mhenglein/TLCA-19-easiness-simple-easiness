import Easy19.Assembly
import Easy19.Readout

namespace Easy19.Simultaneous
open Ty Registry

variable {A B : Type}

theorem tag_map (f : A → B) (a : Ty A) (i) :
    (Readout.tag a i).map f = Readout.tag (a.map f) i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    change arr top (arr (arr ((Readout.tag a i).map f) (a.map f)) (a.map f)) =
      arr top (arr (arr (Readout.tag (a.map f) i) (a.map f)) (a.map f))
    rw [ih]

def wanted (N : Nat → Tm) (R : Rules A) (a : Ty A) (c : Ty A) :=
  ∃ i b, Has R emptyBasis (N i) b ∧ c = Readout.seed a i b

def request (N : Nat → Tm) : Request where
  ask r s := wanted N (rules r s) (atom r)
  preserve := by
    intro A B r s t u f h c w
    obtain ⟨i,b,d,rfl⟩ := w
    refine ⟨i,b.map f,typing h d (fun _ => rfl),?_⟩
    change arr ((Readout.tag (atom r) i).map f) (arr top (b.map f)) =
      arr (Readout.tag (atom t) i) (arr top (b.map f))
    rw [tag_map, ← h.root]
    rfl

/-- The model is constructed from the targets alone. We can use either
    convention for atomic comparisons without changing any typing. -/
def presentation (W : Request) : Version → Rules (Name W)
  | .primitive => (system W).rules
  | .derived => Fresh.saturate (system W).rules

theorem no_edges (W : Request) (i j) (h : (system W).rules.edge i j) :
    Fresh.Matches (system W).rules i j := False.elim h

theorem correct (W : Request) (w : Version) : Valid w (presentation W w) := by
  cases w with
  | primitive => exact (system W).valid
  | derived => exact Fresh.sat_valid (system W).valid.1 (no_edges W)

theorem same (W : Request) (w : Version) (x y : Ty (Name W)) :
    Below (system W).rules x y ↔ Below (presentation W w) x y := by
  cases w with
  | primitive => exact Iff.rfl
  | derived => exact Fresh.same_order (no_edges W) x y

theorem retype {R S : Rules A} (le : ∀ a b, Below R a b → Below S a b)
    {Γ t c} (d : Has R Γ t c) : Has S Γ t c := by
  induction d with
  | var => exact .var _
  | top => exact .top
  | intro _ h => exact .intro h
  | elim _ _ l k => exact .elim l k
  | pair _ _ l k => exact .pair l k
  | weaken _ e h => exact .weaken h (le _ _ e)

theorem regenerate {R S : Rules A} (le : ∀ a b, Below R a b → Below S a b)
    {N a c} (d : Gen R (wanted N R a) c) : Gen S (wanted N S a) c := by
  induction d with
  | all => exact .all
  | seed w =>
    obtain ⟨i,b,h,e⟩ := w
    exact .seed ⟨i,b,retype le h,e⟩
  | meet _ _ l k => exact .meet l k
  | up _ e h => exact .up h (le _ _ e)

def model (W : Request) (w : Version) : EITT w where
  Name := Name W
  countable := countable _
  rules := presentation W w
  valid := correct _ _

theorem proper_model (W : Request) (w : Version) :
    ¬ Below (model W w).rules top (atom (root W)) :=
  fun h => proper (root_none W) ((same W w _ _).mpr h)

def theory (N : Nat → Tm) (w : Version) := model (request N) w

def marker (N : Nat → Tm) (w : Version) : Ty (theory N w).Name :=
  atom (root (request N))

theorem nontrivial (N : Nat → Tm) (w : Version) :
    ¬ Below (theory N w).rules top (marker N w) :=
  proper_model (request N) w

theorem exact_types (N : Nat → Tm) (w : Version) (c : Ty (theory N w).Name) :
    Has (theory N w).rules emptyBasis omega c ↔
      Gen (theory N w).rules (wanted N (theory N w).rules (marker N w)) c := by
  let W := request N
  have forward := fun x y => (same W w x y).mp
  have backward := fun x y => (same W w x y).mpr
  have h : Has (system W).rules emptyBasis omega c ↔
      Gen (system W).rules (wanted N (system W).rules (marker N w)) c :=
    realization W c
  exact ⟨fun e => regenerate forward (h.mp (retype backward e)),
    fun e => retype forward (h.mpr (regenerate backward e))⟩

/-- The unindexed request also gives a direct filter proof for Ω and M. -/
def single (H : Tm) : Request where
  ask r s := Has (rules r s) emptyBasis H
  preserve := by
    intro A B r s t u f h c d
    exact typing h d (fun _ => rfl)

theorem unindexed (H : Tm) (w : Version) (c : Ty (Name (single H))) :
    Has (model (single H) w).rules emptyBasis omega c ↔
    Has (model (single H) w).rules emptyBasis H c := by
  let W := single H
  have forward := fun x y => (same W w x y).mp
  have backward := fun x y => (same W w x y).mpr
  have h : Has (system W).rules emptyBasis omega c ↔
      Gen (system W).rules (Has (system W).rules emptyBasis H) c :=
    realization W c
  have collapse : ∀ {d}, Gen (system W).rules (Has (system W).rules emptyBasis H) d →
      Has (system W).rules emptyBasis H d := by
    intro d hd
    induction hd with
    | all => exact .top
    | seed m => exact m
    | meet _ _ l k => exact .pair l k
    | up _ le l => exact .weaken l le
  exact ⟨fun e => retype forward (collapse (h.mp (retype backward e))),
    fun e => retype forward (h.mpr (.seed (retype backward e)))⟩

end Easy19.Simultaneous
