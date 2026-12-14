import Easy19.Family

/- Arbitrary independent assignments, even for a noncomputable sequence of
   closed targets. The limit relation uses finite prefixes, not a choice axiom. -/
namespace Easy19
open Tm

def Stable (R : Tm → Tm → Prop) :=
  ∀ {s t}, R s t → ∀ σ, R (sub σ s) (sub σ t)

/-- C can restrict the theories, for instance to theories of a specified class
    of models. A single nontrivial congruence must satisfy every equation. -/
def EasyIn (C : (Tm → Tm → Prop) → Prop) (E : Nat → Tm) :=
  (∀ i, Closed (E i)) ∧ ∀ N : Nat → Tm, (∀ i, Closed (N i)) →
    ∃ R, C R ∧ BetaCong R ∧ Stable R ∧ ¬ R K F ∧ ∀ i, R (E i) (N i)

def EasySequence := EasyIn (fun _ => True)

theorem constant_beta {N} (c : Closed N) (x) : Beta (app (lam N) x) N := by
  have e := Theory.beta (E := I) (N := I) N x
  unfold plug at e
  rw [c.sub_eq] at e
  exact e

theorem beta_in {R p q} (r : BetaCong R) (e : Beta p q) : R p q :=
  let c : Closed I := Nat.zero_lt_succ _
  e.minimal c c r (r.refl I)

/-- A constant head forces every one of its fixed points to the same value. -/
theorem BetaCong.fixed_const {R H t N} (r : BetaCong R) (e : Beta t (Tm.app H t))
    (n : Closed N) (k : R H (Tm.lam N)) : R t N :=
  r.trans (beta_in r e) (r.trans (r.app k (r.refl _)) (beta_in r (constant_beta n _)))

/-- The same theory realizes the diagonalized assignments. -/
theorem EasyIn.diagonal {C E} (h : EasyIn C E) :
    EasyIn C (fun i => fixTerm (E i)) := by
  refine ⟨fun i => fix_closed (h.1 i), ?_⟩
  intro N n
  obtain ⟨R, c, r, stable, ok, eq⟩ :=
    h.2 (fun i => lam (N i)) (fun i => Scoped.weaken (n i))
  exact ⟨R,c,r,stable,ok,fun i => r.fixed_const (fix_unfold (h.1 i)) (n i) (eq i)⟩

/-- Any two different indices can be assigned opposite projections. -/
theorem EasyIn.distinct {C E} (h : EasyIn C E) {i j : Nat} (ne : i ≠ j) :
    ¬ Beta (E i) (E j) := by
  let N := fun k => if k = i then K else F
  have n : ∀ k, Closed (N k) := by
    intro k
    unfold N
    split
    · exact Nat.lt_succ_self _
    · exact Nat.zero_lt_succ _
  obtain ⟨_, _, r, _, ok, eq⟩ := h.2 N n
  have l := eq i
  have u := eq j
  unfold N at l u
  rw [if_pos rfl] at l
  rw [if_neg (fun e => ne e.symm)] at u
  exact fun b => ok (r.trans (r.symm l) (r.trans (beta_in r b) u))

namespace Family

/-- Conditional model-class version. The existence of models realizing the
    input sequence is separate from the constructive syntactic proof below. -/
theorem transfer {C} {P : Nat → Tm} (h : EasyIn C (fun i => app omega (P i))) (w : Version) :
    EasyIn C (fun i => code (P i)) ∧ ∀ i, ¬ FilterSimple w (code (P i)) :=
  ⟨h.diagonal, fun i s => no_pointwise w (P i) (filter_iff.mp s)⟩

/-- A closed program G gives one equation for the entire family. -/
def program (G : Tm) := lam (lam (app G (var 1)))

theorem run {G} (g : Closed G) :
    Consistent omega (program G) ∧
    ∀ P, Closed P → Theory omega (program G) (code P) (app G P) := by
  have cg : Closed (program G) := ⟨Scoped.weaken (Scoped.weaken g), Nat.lt_succ_self _⟩
  refine ⟨omega_easy.2 _ cg, ?_⟩
  intro P p
  have first := Theory.beta (E := omega) (N := program G) (lam (app G (var 1))) P
  change Theory omega (program G) (app (program G) P)
    (lam (app (sub _ G) (ren Nat.succ P))) at first
  rw [g.sub_eq, p.ren_eq] at first
  apply (fix_unfold (H := app omega P) ⟨omega_closed,p⟩).trans
  apply (Theory.app ((Theory.app Theory.extra (.refl P)).trans first) (.refl _)).trans
  exact Theory.lift (.refl I) (constant_beta (N := app G P) ⟨g,p⟩ _)

theorem common {N} (n : Closed N) :
    ∃ G, Consistent omega G ∧ ∀ P, Closed P → Theory omega G (code P) N :=
  let r := run (G := lam N) (Scoped.weaken n)
  ⟨_, r.1, fun P p => (r.2 P p).trans (Theory.lift (.refl I) (constant_beta n P))⟩

end Family

namespace Sequence

theorem closed_number (n) : Closed (number n) := by
  induction n with
  | zero => exact Nat.lt_succ_self _
  | succ _ ih => exact ⟨Nat.zero_lt_succ _, Scoped.weaken (Scoped.weaken ih)⟩

/-- The first k entries of the target sequence as a finite case analysis. -/
def lookup : Nat → (Nat → Tm) → Tm
  | 0, _ => I
  | k+1, N => lam (app (app (var 0) (N 0)) (lookup k (fun i => N (i+1))))

theorem lookup_closed {N} (h : ∀ i, Closed (N i)) (k) : Closed (lookup k N) := by
  induction k generalizing N with
  | zero => exact Nat.zero_lt_succ _
  | succ k ih =>
    exact ⟨⟨Nat.zero_lt_succ _, Scoped.weaken (h 0)⟩, Scoped.weaken (ih (fun i => h (i+1)))⟩

theorem lookup_eq {N} (h : ∀ i, Closed (N i)) (k i) (hi : i < k) :
    Beta (app (lookup k N) (number i)) (N i) := by
  induction k generalizing N i with
  | zero => exact False.elim (Nat.not_lt_zero _ hi)
  | succ k ih =>
    let tail := fun i => N (i+1)
    have t : ∀ i, Closed (tail i) := fun i => h (i+1)
    have step := Theory.beta (E := I) (N := I)
      (app (app (var 0) (N 0)) (lookup k tail)) (number i)
    change Beta (app (lookup (k+1) N) (number i))
      (app (app (number i) (sub _ (N 0))) (sub _ (lookup k tail))) at step
    rw [(h 0).sub_eq, (lookup_closed t k).sub_eq] at step
    apply step.trans
    cases i with
    | zero => exact proj_left _ _
    | succ i =>
      have a := Theory.beta (E := I) (N := I) (lam (app (var 0) (number i))) (N 0)
      change Beta (app (number (i+1)) (N 0)) (lam (app (var 0) (sub _ (number i)))) at a
      rw [(closed_number i).sub_eq] at a
      apply (Theory.app a (.refl _)).trans
      have b := Theory.beta (E := I) (N := I) (app (var 0) (number i)) (lookup k tail)
      change Beta _ (app (lookup k tail) (sub _ (number i))) at b
      rw [(closed_number i).sub_eq] at b
      exact b.trans (ih t i (Nat.lt_of_succ_lt_succ hi))

/-- A single program can be chosen separately for each finite request. -/
def Selects (P N : Nat → Tm) (k : Nat) (G : Tm) :=
  Closed G ∧ ∀ i, i < k → Beta (app G (P i)) (N i)

def Selectable (P : Nat → Tm) :=
  (∀ i, Closed (P i)) ∧ ∀ N : Nat → Tm, (∀ i, Closed (N i)) →
    ∀ k, ∃ G, Selects P N k G

theorem Selects.cut {P N k l G} (h : Selects P N k G) (le : l ≤ k) :
    Selects P N l G :=
  ⟨h.1, fun i hi => h.2 i (Nat.lt_of_lt_of_le hi le)⟩

/-- Quantify over every program solving some finite prefix. No choice of
    one program per length and no nesting of the theories are needed. -/
def eventual (H : Tm) (P N : Nat → Tm) (p q : Tm) :=
  ∃ k, ∀ G, Selects P N k G → Theory H G p q

theorem congr (H P N) : BetaCong (eventual H P N) := by
  constructor
  · exact fun t => ⟨0, fun _ _ => .refl t⟩
  · rintro _ _ ⟨k,e⟩
    exact ⟨k,fun j m => (e j m).symm⟩
  · rintro _ _ _ ⟨k,e⟩ ⟨l,f⟩
    exact ⟨k + l,fun j m => .trans (e j (m.cut (Nat.le_add_right _ _)))
      (f j (m.cut (Nat.le_add_left _ _)))⟩
  · rintro _ _ _ _ ⟨k,e⟩ ⟨l,f⟩
    exact ⟨k + l,fun j m => .app (e j (m.cut (Nat.le_add_right _ _)))
      (f j (m.cut (Nat.le_add_left _ _)))⟩
  · rintro _ _ ⟨k,e⟩
    exact ⟨k,fun j m => .lam (e j m)⟩
  · exact fun t u => ⟨0,fun _ _ => .beta t u⟩

theorem selection {P H} (s : Selectable P) (h : Easy H) :
    EasySequence (fun i => app H (P i)) := by
  refine ⟨fun i => ⟨h.1, s.1 i⟩, ?_⟩
  intro N n
  refine ⟨eventual H P N, True.intro, congr H P N, ?_, ?_, ?_⟩
  · rintro _ _ ⟨k,e⟩ σ
    exact ⟨k,fun j m => .subst σ (e j m)⟩
  · rintro ⟨k,e⟩
    obtain ⟨G,g⟩ := s.2 N n k
    exact consistency_test.mp (h.2 _ g.1) (e G g)
  · intro i
    refine ⟨i+1, ?_⟩
    intro G g
    exact .trans (.app .extra (.refl _)) (Theory.lift (.refl I) (g.2 i (Nat.lt_succ_self i)))

theorem scott : Selectable number :=
  ⟨closed_number, fun N n k => ⟨lookup k N, lookup_closed n k, lookup_eq n k⟩⟩

theorem indexed {H} (h : Easy H) : EasySequence (fun i => app H (number i)) :=
  selection scott h

theorem general {P} (s : Selectable P) :
    EasySequence (fun i => Family.code (P i)) ∧
      ∀ i, ¬ SimpleEasy (Family.code (P i)) ∧ ¬ SimpleEasyCS (Family.code (P i)) :=
  ⟨EasyIn.diagonal (selection s omega_easy), fun i => (Family.witness (s.1 i)).2⟩

def E (i : Nat) := Family.code (number i)

/-- Every closed target sequence, with no effectiveness or normalization restriction. -/
theorem simultaneous : EasySequence E := EasyIn.diagonal (indexed omega_easy)

theorem distinct {i j} (ne : i ≠ j) : ¬ Beta (E i) (E j) :=
  EasyIn.distinct simultaneous ne

theorem separation (w : Version) :
    EasySequence E ∧ (∀ i j, i ≠ j → ¬ Beta (E i) (E j)) ∧
    ∀ i, Easy (E i) ∧ Unsolvable (E i) ∧ ¬ SimpleEasy (E i) ∧
      ¬ SimpleEasyCS (E i) ∧ ¬ FilterSimple w (E i) := by
  refine ⟨simultaneous, fun _ _ ne => distinct ne, ?_⟩
  intro i
  have c := closed_number i
  obtain ⟨easy,unsolvable,_,_,_,filters⟩ := Family.separation c w
  obtain ⟨al,cs⟩ := (Family.witness c).2
  exact ⟨easy,unsolvable,al,cs,filters⟩

end Sequence
end Easy19
