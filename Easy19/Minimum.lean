import Easy19.Invariant

/- Minimality for the unary certificate format, with h = (d d) z.
   No cardinality bound on unrelated proof methods is claimed. -/
namespace Easy19.Test
open Ty

def Five (W : Type) :=
  ∃ d o f m z : W, d ≠ o ∧ d ≠ f ∧ d ≠ m ∧ d ≠ z ∧
    o ≠ f ∧ o ≠ m ∧ o ≠ z ∧ f ≠ m ∧ f ≠ z ∧ m ≠ z

theorem five_necessary {W} {T : Table W} (k : Certificate T b)
    (head : k.h = T.op (T.op k.d k.d) T.z) : Five W := by
  let o := T.op k.d k.d
  have ob : Sat T b o := (k.expansion k.d).mp k.accept k.d k.accept
  have ha : Sat T a k.h := head.symm ▸ ob T.z True.intro
  have mb : ¬ Sat T b T.m := fun h => k.reject (least T b h k.d)
  have mo : o ≠ T.m := fun e => mb (e ▸ ob)
  have mz : T.m ≠ T.z := fun e => T.no (e.symm ▸ T.yes)
  have fz : k.f ≠ T.z := by
    intro e
    exact mz (k.diagonal.symm.trans ((congrArg (fun x => T.op x k.f) e).trans (T.z_row k.f)))
  refine ⟨k.d,o,k.f,T.m,T.z,fun e => k.reject (e.symm ▸ ob), ?_,
    fun e => T.no (e ▸ k.accept), fun e => k.reject (e.symm ▸ greatest T b),
    ?_, mo, ?_, ?_, fz, mz⟩
  · intro e
    exact mo ((congrArg (fun x => T.op x x) e).trans k.diagonal)
  · intro e
    have fb : Sat T b k.f := e ▸ ob
    have fm := fb k.f True.intro
    rw [k.diagonal] at fm
    exact T.no fm
  · intro e
    have hz : k.h = T.z :=
      head.trans ((congrArg (fun x => T.op x T.z) e).trans (T.z_row _))
    have eq := (k.diagonal.symm.trans (k.f_row k.f))
    rw [hz, T.z_row] at eq
    exact mz eq
  · intro e
    have out := (k.expansion k.h).mp ha (T.op o o) (ob o True.intro)
    rw [← k.f_row, e, T.m_row] at out
    exact mb out

/-- The five displayed values are attained by the existing table. -/
theorem five_attained : Five Unary.Value :=
  five_necessary Unary.cert rfl

end Easy19.Test
