module

public import Mathlib.AlgebraicTopology.SimplicialSet.KanComplex
public import StableAdams.AlgebraicTopology.AdamsConjecture.EtaleGammaSpace.LocallyFiniteTypeDomain
public import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.Basic
import StableAdams.AlgebraicGeometry.EtaleHomotopy.Completion.ContractibleSource
import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.ModelStructure
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# `K = ét_C(Spec ℂ)` is weakly contractible, from the coefficient properties of `C`

The comparison `StableAdams.EtaleHomotopyType.etC_specField_contractible` gives the weak contractibility of
`etC Ω C (constSpec ℂ) : SSet.{1}` from three properties of the coefficient functor
`C : SSet.{0} ⥤ SSet.{0}` and a geometric point `ℂ →+* Ω`. These three properties are recorded as
`CoefficientProps C`; for the intended Bousfield–Kan completion they are
**not** proved here.

* `Kt_contractible`: `toUnit K` is a weak equivalence.

The universe step is retained: `C` acts on `SSet.{0}`, `K` lives in `SSet.{1}`.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory HomotopicalAlgebra
  MorphismProperty

namespace StableAdams.AlgebraicPermutativeCategories

namespace EtGamma

/-- **The coefficient properties required by the contractibility comparison.** -/
structure CoefficientProps (C : SSet.{0} ⥤ SSet.{0}) : Prop where
  /-- `C` has Kan values. -/
  kan : ∀ A, SSet.KanComplex (C.obj A)
  /-- `C` preserves weak equivalences. -/
  weq : ∀ {A B : SSet.{0}} (f : A ⟶ B), StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence f →
    StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence (C.map f)
  /-- `C` of the point is weakly contractible. -/
  point : StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence (toUnit (C.obj (𝟙_ SSet.{0})))

variable (Ω : Type) [Field Ω] (C : SSet.{0} ⥤ SSet.{0})

/-- **`K = ét_C(Spec ℂ)` is weakly contractible.** -/
theorem Kt_contractible (hC : CoefficientProps C) (h : Nonempty (ℂ →+* Ω)) :
    StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence (toUnit (Kt Ω C)) :=
  have := hC.kan
  StableAdams.EtaleHomotopyType.etC_specField_contractible (K := ℂ) Ω C hC.weq hC.point h

attribute [local instance] StableAdams.GammaSpaceHomotopyTheory.KanQuillen.modelCategory

end EtGamma

end StableAdams.AlgebraicPermutativeCategories
