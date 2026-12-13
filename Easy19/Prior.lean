import Easy19.FilterProblem

/- A dependency check for the literature review of TLCA 19.
   This file does not import Registry, Assembly, Simultaneous or FilterSequence.
   It is a CONDITIONAL deduction. ADL22Omega below is the named paper input.
   No part of the 2004 realization theorem is claimed to be formalized here. -/
namespace Easy19.Prior
open Easy19 Easy19.Ty Easy19.Tm

abbrev System := EITT .primitive
abbrev Question := (S : System) → Ty S.Name → Prop

/-- Enough data about a conservative union. The stages themselves need
    not be nested for the argument below. In an increasing chain all of
    these properties hold by conservativity and the definition of union. -/
structure Cover (S : System) where
  stage : Nat → System
  inc : (n : Nat) → (stage n).Name → S.Name
  old : ∀ n, Conservative (stage n).rules S.rules (inc n)
  names : ∀ a : S.Name, ∃ k : Nat, ∀ n, k ≤ n → ∃ b, inc n b = a

/-- Slightly stronger tests than ADL Definition 20. The first includes
    upward closure, hence respects mutual subtyping. The second works
    for every conservative cover, hence also for increasing chains.
    The last ensures the sets to be enumerated are nonempty. -/
def Applicable (P : Question) :=
  (∀ (S T : System) (f : S.Name → T.Name), Conservative S.rules T.rules f →
    ∀ c d, Below T.rules (c.map f) d → P S c → P T d) ∧
  (∀ (S : System) (D : Cover S) c, P S c →
    ∃ n b, b.map (D.inc n) = c ∧ P (D.stage n) b) ∧
  (∀ S, P S top)

/-- External input from ADL 2004, Thm 22 with Thm 27 and the
    nontriviality proved in the construction on p. 15. -/
def ADL22Omega : Prop :=
  ∀ P : Question, Applicable P →
    ∃ S : System, (∃ a, ¬ Below S.rules top a) ∧
      ∀ c, Has S.rules emptyBasis omega c ↔ Gen S.rules (P S) c

def query (N : Nat → Tm) : Question := fun S d =>
  Below S.rules top d ∨ ∃ (i : Nat) (a B : Ty S.Name),
    ¬ Below S.rules top a ∧ Has S.rules emptyBasis (N i) B ∧
    Below S.rules (arr (Readout.tag a i) B) d

theorem move {A B} {R : Rules A} {S : Rules B} {f : A → B}
    (u : Conservative R S f) {Γ Δ t c} (h : Has R Γ t c)
    (g : ∀ i, Δ i = (Γ i).map f) : Has S Δ t (c.map f) := by
  induction h generalizing Δ with
  | var i => rw [← g i]; exact .var _
  | top => exact .top
  | intro _ k =>
    refine .intro (k ?_)
    intro i
    cases i with
    | zero => rfl
    | succ i => exact g i
  | elim _ _ l k => exact .elim (l g) (k g)
  | pair _ _ l k => exact .pair (l g) (k g)
  | weaken _ e k => exact .weaken (k g) ((u.2 _ _).mp e)

theorem persistent (N : Nat → Tm) (S T : System) (f : S.Name → T.Name)
    (u : Conservative S.rules T.rules f)
    (c d) (le : Below T.rules (c.map f) d) (h : query N S c) : query N T d := by
  cases h with
  | inl topC => exact .inl (.trans ((u.2 _ _).mp topC) le)
  | inr q =>
    obtain ⟨i,a,b,bad,ht,sub⟩ := q
    have v := (u.2 _ _).mp sub
    change Below T.rules (arr ((Readout.tag a i).map f) (b.map f)) (c.map f) at v
    rw [Simultaneous.tag_map] at v
    exact .inr ⟨i,a.map f,b.map f,fun k => bad ((u.2 top a).mpr k),
      move u ht (fun _ => rfl),.trans v le⟩

variable {S : System}

theorem capture (D : Cover S) (c : Ty S.Name) :
    ∃ k : Nat, ∀ n, k ≤ n → ∃ b : Ty (D.stage n).Name, b.map (D.inc n) = c := by
  induction c with
  | top => exact ⟨0,fun _ _ => ⟨top,rfl⟩⟩
  | atom a =>
    obtain ⟨k,g⟩ := D.names a
    refine ⟨k,?_⟩
    intro n hn
    obtain ⟨b,e⟩ := g n hn
    exact ⟨atom b,congrArg atom e⟩
  | meet _ _ l r =>
    obtain ⟨i,g⟩ := l
    obtain ⟨j,h⟩ := r
    refine ⟨i+j,?_⟩
    intro n hn
    obtain ⟨a,rfl⟩ := g n (Nat.le_trans (Nat.le_add_right i j) hn)
    obtain ⟨b,rfl⟩ := h n (Nat.le_trans (Nat.le_add_left j i) hn)
    exact ⟨meet a b,rfl⟩
  | arr _ _ l r =>
    obtain ⟨i,g⟩ := l
    obtain ⟨j,h⟩ := r
    refine ⟨i+j,?_⟩
    intro n hn
    obtain ⟨a,rfl⟩ := g n (Nat.le_trans (Nat.le_add_right i j) hn)
    obtain ⟨b,rfl⟩ := h n (Nat.le_trans (Nat.le_add_left j i) hn)
    exact ⟨arr a b,rfl⟩

/-- A derivation at the union can use new intermediate types not present
    in the conclusion. Capture these too. No assumption that an old
    typing in a bigger theory automatically reflects to the smaller one. -/
theorem finite_typing (D : Cover S) {Γ t c} (h : Has S.rules Γ t c) :
    ∃ k : Nat, ∀ n, k ≤ n → ∀ (Δ : Basis (D.stage n).Name) (b : Ty (D.stage n).Name),
      (∀ i, (Δ i).map (D.inc n) = Γ i) → b.map (D.inc n) = c →
      Has (D.stage n).rules Δ t b := by
  induction h with
  | var i =>
    refine ⟨0,?_⟩
    intro n _ Δ b g e
    refine .weaken (.var i) (((D.old n).2 _ _).mpr ?_)
    rw [e,g]
    exact .refl _
  | top =>
    refine ⟨0,?_⟩
    intro n _ Δ b _ e
    cases b <;> first | exact .top | cases e
  | intro _ k =>
    obtain ⟨i,l⟩ := k
    refine ⟨i,?_⟩
    intro n hn Δ b g e
    cases b with
    | arr a b =>
      refine .intro (l n hn (push a Δ) b ?_ (Ty.arr.inj e).2)
      intro j
      cases j with
      | zero => exact (Ty.arr.inj e).1
      | succ j => exact g j
    | _ => cases e
  | @elim Γ t v a b _ _ ih ik =>
    obtain ⟨i,l⟩ := ih
    obtain ⟨j,r⟩ := ik
    obtain ⟨z,w⟩ := capture D a
    refine ⟨i+j+z,?_⟩
    intro n hn Δ b' g e
    have ij := Nat.le_trans (Nat.le_add_right (i+j) z) hn
    obtain ⟨a',ea⟩ := w n (Nat.le_trans (Nat.le_add_left z (i+j)) hn)
    refine .elim (a := a') (l n (Nat.le_trans (Nat.le_add_right i j) ij) Δ (arr a' b') g ?_)
      (r n (Nat.le_trans (Nat.le_add_left j i) ij) Δ a' g ea)
    change arr (a'.map (D.inc n)) (b'.map (D.inc n)) = _
    rw [ea,e]
  | pair _ _ ih ik =>
    obtain ⟨i,l⟩ := ih
    obtain ⟨j,r⟩ := ik
    refine ⟨i+j,?_⟩
    intro n hn Δ b g e
    cases b with
    | meet a b =>
      exact .pair (l n (Nat.le_trans (Nat.le_add_right i j) hn) Δ a g (Ty.meet.inj e).1)
        (r n (Nat.le_trans (Nat.le_add_left j i) hn) Δ b g (Ty.meet.inj e).2)
    | _ => cases e
  | @weaken Γ t a b _ le ih =>
    obtain ⟨i,l⟩ := ih
    obtain ⟨j,r⟩ := capture D a
    refine ⟨i+j,?_⟩
    intro n hn Δ b' g e
    obtain ⟨a',ea⟩ := r n (Nat.le_trans (Nat.le_add_left j i) hn)
    refine .weaken (l n (Nat.le_trans (Nat.le_add_right i j) hn) Δ a' g ea)
      (((D.old n).2 _ _).mpr ?_)
    rw [ea,e]
    exact le

theorem appears (N : Nat → Tm) (T : System) (D : Cover T) (c : Ty T.Name)
    (q : query N T c) : ∃ n b, b.map (D.inc n) = c ∧ query N (D.stage n) b := by
  obtain ⟨j,g⟩ := capture D c
  cases q with
  | inl e =>
    obtain ⟨c',ec⟩ := g j (.refl)
    refine ⟨j,c',ec,.inl (((D.old j).2 top c').mpr ?_)⟩
    rw [ec]
    exact e
  | inr h =>
    obtain ⟨i,a,B,bad,ht,le⟩ := h
    obtain ⟨k,l⟩ := capture D a
    obtain ⟨m,r⟩ := capture D B
    obtain ⟨w,u⟩ := finite_typing D ht
    let n := j+k+(m+w)
    have jk : j+k ≤ n := Nat.le_add_right _ _
    have mw : m+w ≤ n := Nat.le_add_left _ _
    obtain ⟨c',ec⟩ := g n (Nat.le_trans (Nat.le_add_right _ _) jk)
    obtain ⟨a',ea⟩ := l n (Nat.le_trans (Nat.le_add_left _ _) jk)
    obtain ⟨B',eb⟩ := r n (Nat.le_trans (Nat.le_add_right _ _) mw)
    refine ⟨n,c',ec,.inr ⟨i,a',B',?_,u n (Nat.le_trans (Nat.le_add_left _ _) mw)
      emptyBasis B' (fun _ => rfl) eb,?_⟩⟩
    · intro v
      have vp := ((D.old n).2 top a').mp v
      rw [ea] at vp
      exact bad vp
    · apply ((D.old n).2 _ _).mpr
      change Below T.rules (arr ((Readout.tag a' i).map (D.inc n)) (B'.map (D.inc n)))
        (c'.map (D.inc n))
      rw [Simultaneous.tag_map,ea,eb,ec]
      exact le

theorem continuous (N : Nat → Tm) : Applicable (query N) :=
  ⟨persistent N,appears N,fun _ => .inl (.refl _)⟩

/-- The filter produced for N already makes Ω s_i equal N_i.
    Use the published application and arrow-generation laws, represented
    here by the project's inversion and observation lemmas. -/
theorem read {N : Nat → Tm} (h : ∀ i, Closed (N i))
    {a : Ty S.Name} (bad : ¬ Below S.rules top a)
    (realized : ∀ c, Has S.rules emptyBasis omega c ↔ Gen S.rules (query N S) c)
    (i : Nat) : FilterTheory.eqn S.rules (app omega (number i)) (N i) := by
  intro Γ c
  constructor
  · intro d
    obtain ⟨p,f,u⟩ := application_generation d
    have ofn := f.locality omega_closed emptyBasis
      (fun j k => False.elim (Nat.not_lt_zero j k))
    have sound : ∀ b, Gen S.rules (query N S) b → Observe S.rules p (Has S.rules Γ (N i)) b := by
      intro b e
      induction e with
      | all => exact True.intro
      | seed q =>
        cases q with
        | inl le => exact observe_mono S.valid p (type_filter _ _ _) le True.intro
        | inr q =>
          obtain ⟨j,r,B,below,ht,le⟩ := q
          apply observe_mono S.valid p (type_filter _ _ _) le
          intro sub
          have k := (Readout.number_tag S.valid below j i Γ).mp (u.weaken sub)
          cases k
          exact ht.basis (fun _ => .all _)
      | meet _ _ l r => exact ⟨l,r⟩
      | up _ le l => exact observe_mono S.valid p (type_filter _ _ _) le l
    exact sound _ ((realized _).mp ofn) (.refl _)
  · intro d
    have ht := d.locality (h i) emptyBasis (fun j k => False.elim (Nat.not_lt_zero j k))
    have gen : Gen S.rules (query N S) (arr (Readout.tag a i) c) :=
      .seed (.inr ⟨i,a,c,bad,ht,.refl _⟩)
    exact .elim (((realized _).mpr gen).basis (fun _ => .all _))
      ((Readout.number_tag S.valid bad i i Γ).mpr rfl)

/-- One application of the paper input, with λx.N_i as targets. -/
theorem primitive (paper : ADL22Omega) {N : Nat → Tm} (h : ∀ i, Closed (N i)) :
    ∃ T : System, (∃ a, ¬ Below T.rules top a) ∧
      ∀ i, FilterTheory.eqn T.rules (Sequence.E i) (N i) := by
  let V := fun i => lam (N i)
  have hv : ∀ i, Closed (V i) := fun i => Scoped.weaken (h i)
  obtain ⟨T,⟨a,bad⟩,realized⟩ := paper (query V) (continuous V)
  refine ⟨T,⟨a,bad⟩,?_⟩
  intro i
  have r := FilterTheory.beta_cong T.valid
  have es := read hv bad realized i
  have e : Beta (Sequence.E i) (app (app omega (number i)) (Sequence.E i)) :=
    fix_unfold (H := app omega (number i)) ⟨omega_closed,Sequence.closed_number i⟩
  exact r.trans (beta_in r e)
    (r.trans (r.app es (r.refl _)) (beta_in r (constant_beta (h i) (Sequence.E i))))

theorem convention (T : System) (w : Version) :
    ∃ R : Rules T.Name, Valid w R ∧ ∀ a b, Below T.rules a b ↔ Below R a b := by
  cases w with
  | primitive => exact ⟨T.rules,T.valid,fun _ _ => Iff.rfl⟩
  | derived =>
    have m : ∀ i j, T.rules.edge i j → Fresh.Matches T.rules i j :=
      fun _ _ e => match_branch T.valid e
    exact ⟨Fresh.saturate T.rules,Fresh.sat_valid T.valid.1 m,Fresh.same_order m⟩

theorem assignments (paper : ADL22Omega) (w : Version) {N : Nat → Tm}
    (h : ∀ i, Closed (N i)) :
    ∃ T : EITT w, (∃ a, ¬ Below T.rules top a) ∧
      ∀ i, FilterTheory.eqn T.rules (Sequence.E i) (N i) := by
  obtain ⟨S,⟨a,bad⟩,e⟩ := primitive paper h
  obtain ⟨R,v,m⟩ := convention S w
  refine ⟨⟨S.Name,S.countable,R,v⟩,⟨a,fun d => bad ((m top a).mpr d)⟩,?_⟩
  intro i Γ c
  have f := fun a b => (m a b).mp
  have g := fun a b => (m a b).mpr
  exact ⟨fun d => Simultaneous.retype f ((e i Γ c).mp (Simultaneous.retype g d)),
    fun d => Simultaneous.retype f ((e i Γ c).mpr (Simultaneous.retype g d))⟩

/-- The same target as Simultaneous.semantic, conditional only on ADL22Omega. -/
theorem consequence (paper : ADL22Omega) (w : Version) :
    Simultaneous.SemanticAssignments w := by
  intro N h
  obtain ⟨T,⟨a,bad⟩,e⟩ := assignments paper w h
  have d := Simultaneous.separates_projections T.valid bad
  refine ⟨T,_,d.1,d.2,?_⟩
  intro i b
  exact interpretation.trans ((e i emptyBasis b).trans interpretation.symm)

/-- All equations in one stable, proper theory of the requested class. -/
theorem sequence (paper : ADL22Omega) (w : Version) :
    EasyIn (InFilters w) Sequence.E := by
  refine ⟨fun i => fix_closed ⟨omega_closed,Sequence.closed_number i⟩,?_⟩
  intro N h
  obtain ⟨T,⟨a,bad⟩,e⟩ := assignments paper w h
  exact ⟨FilterTheory.eqn T.rules,⟨T,rfl⟩,FilterTheory.beta_cong T.valid,
    FilterTheory.stable T.valid,FilterTheory.proper T.valid bad,e⟩

end Easy19.Prior
