module

public import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
public import Mathlib.RingTheory.Algebraic.Defs
public import Mathlib.RingTheory.Finiteness.Defs
import Mathlib.Tactic.TypeStar
import StableAdams.Tactic.Extensions

@[expose] public section

namespace StableAdams

open IntermediateField

/-- If `K / F` is a field extension, `F` is finite and `a : K` is algebraic over `F`,
then `F⟮a⟯` is finite-dimensional over `F` and finite as a set. -/
theorem finite_adjoin_singleton_of_isAlgebraic {F : Type*} {K : Type*} [Field F] [Field K]
    [Algebra F K] [Finite F] (a : K) (ha : IsAlgebraic F a) :
    Module.Finite F F⟮a⟯ ∧ Finite F⟮a⟯ := by
  have hfin : Module.Finite F F⟮a⟯ := adjoin.finiteDimensional ha.isIntegral
  exact ⟨hfin, Module.finite_of_finite F⟩

end StableAdams
