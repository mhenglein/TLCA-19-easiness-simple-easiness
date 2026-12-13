import Easy19.Family

/- The table's absorbing value detects exactly the types equivalent to top. -/
namespace Easy19.Test
open Ty
variable {W : Type} {T : Table W} {r : Ty Unit} {w : Version}

theorem top_of_absorbing (T : Table W) (R : Rules Unit) (c : Ty Unit) :
    Sat T c T.m → Below R top c := by
  induction c with
  | top => exact fun _ => .refl _
  | atom => exact fun h => False.elim (T.no h)
  | meet _ _ l r => exact fun h => .trans (.idem _) (.mono (l h.1) (r h.2))
  | arr p _ _ k =>
    intro h
    have out := h T.z (greatest T p)
    rw [T.m_row] at out
    exact .trans .eta (.arrow (.all _) (k out))

theorem old_types (k : Certificate T r) {H} (e : ∀ ρ, Eval T ρ H k.h) (c) :
    Has (singleRules w r) emptyBasis (fixTerm H) c ↔ Below (singleRules w r) top c :=
  ⟨fun h => top_of_absorbing T _ c
    (sound_has k h (eval_fix k e (fun _ => T.z)) (fun _ => True.intro)),
    fun le => .weaken .top le⟩

theorem unary_old (w : Version) (P c) :
    Has (singleRules w b) emptyBasis (Family.code P) c ↔ Below (singleRules w b) top c :=
  old_types Unary.cert (Unary.head P) c

theorem original_old (w : Version) (c) :
    Has (rules w) emptyBasis M c ↔ Below (rules w) top c :=
  old_types first (eval_omega first) c

end Easy19.Test

namespace Easy19
open Ty

/-- If the old typing filter is bottom, an exact request must already
    entail every forced old consequence of every weaker request. -/
theorem exact_consequence {w} {T : EITT w} {t : Tm} {z a b : Ty T.Name}
    (bottom : ∀ c, Has T.rules emptyBasis t c → Below T.rules top c)
    (force : ∀ (U : EITT w) (i : T.Name → U.Name), Conservative T.rules U.rules i →
      Has U.rules emptyBasis t (a.map i) → Has U.rules emptyBasis t (b.map i))
    (za : Below T.rules z a) (ex : CanExtend T t z) : Below T.rules z b := by
  obtain ⟨U,i,cons,h⟩ := ex
  have hz := (h (z.map i)).mpr ⟨top,.top,.right _ _⟩
  have hb := force U i cons (.weaken hz ((cons.2 _ _).mp za))
  obtain ⟨c,hc,le⟩ := (h _).mp hb
  exact .trans (.trans (.idem z) (.mono (.trans (.all z) (bottom c hc)) (.refl z)))
    ((cons.2 (meet c z) b).mpr le)

namespace Test

theorem unary_request (w : Version) (P : Tm) {z}
    (za : Below (singleRules w b) z a) (zb : ¬ Below (singleRules w b) z b) :
    ¬ CanExtend (singleTheory w b) (Family.code P) z := by
  intro ex
  apply zb
  apply exact_consequence (T := singleTheory w b) (t := Family.code P)
    (fun c => (unary_old w P c).mp) _ za ex
  intro U i cons
  have out := (cons.2 a (arr a b)).mp (.unfoldAt ())
  have back := (cons.2 (arr a b) a).mp (.foldAt ())
  apply fixed_forces
  intro Γ
  exact .weaken (.elim (omega_arrow out back Γ) .top) out

theorem original_request (w : Version) {z}
    (za : Below (rules w) z a) (zb : ¬ Below (rules w) z b) :
    ¬ CanExtend (base w) M z := by
  intro ex
  apply zb
  apply exact_consequence (T := base w) (t := M) (fun c => (original_old w c).mp) _ za ex
  intro U i cons
  have out := (cons.2 a (arr a (arr a b))).mp (.unfoldAt ())
  have back := (cons.2 (arr a (arr a b)) a).mp (.foldAt ())
  exact fixed_forces (H := omega) (omega_arrow out back)

theorem request_example (w : Version) (P) :
    ¬ CanExtend (singleTheory w b) (Family.code P) (meet a (arr b a)) := by
  apply unary_request w P (.left _ _)
  intro le
  apply Unary.cert.reject
  apply sound_below Unary.cert le
  refine ⟨Unary.cert.accept, ?_⟩
  intro y hy
  have h := hy .d True.intro
  cases y with
  | o | z => exact True.intro
  | f => exact False.elim (hy .o True.intro)
  | _ => exact False.elim h

/-- This example genuinely strengthens a. The table alone does not
    distinguish the requests, so use the principal-argument test. -/
theorem request_strict (w : Version) :
    ¬ Below (singleRules w b) a (meet a (arr b a)) := by
  intro h
  have bad : ¬ Below (singleRules w b) b a :=
    fun le => sound_below Unary.cert le .o (fun _ _ => True.intro)
  have probe : Observe (singleRules w b) b (principal (singleRules w b) top) (arr a b) :=
    fun le => False.elim (bad le)
  have le : Below (singleRules w b) (arr a b) (arr b a) :=
    .trans (.foldAt ()) (.trans h (.right _ _))
  have topA := observe_mono (singleValid w b) b (principal_filter _ top) le probe (.refl _)
  exact sound_below Unary.cert topA .m True.intro

end Test
end Easy19
