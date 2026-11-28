module

public import StableAdams.AlgebraicTopology.SphericalFibration.SelfEquivalence.LocalizedSuspensionSpectrum.Automorphism.HomotopyGroupMap
import all StableAdams.AlgebraicTopology.SphericalFibration.SelfEquivalence.LocalizedSuspensionSpectrum.Automorphism.LocalizationUnitLift

@[expose] public section

attribute [local irreducible] StableAdams.SmashingLocalization.symSimplicial

open CategoryTheory Opposite Simplicial Topology MonoidalCategory SimplicialCategory
open StableAdams.GammaSpaceHomotopyTheory StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SmashingLocalization StableAdams.SectionedFibrationClassification.SymSp
open StableAdams.LocalizedTwoSphere.PositiveBar StableAdams.ConnectiveComplexKTheory.ContData

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace StableAdams.EvenPicardSpectrum.MayRectification
open private E K up rawLabel mark vertexParam vertex_val from StableAdams.AlgebraicTopology.SphericalFibration.SelfEquivalence.LocalizedSuspensionSpectrum.Automorphism.LocalizationUnitLift
attribute [local instance] symSimplicial

variable (X : PtSSet.{1}) [∀ U : SimplexCategoryᵒᵖ, Small.{0} ((PtSSet.toSSet.obj X).obj U)]

theorem nativePositiveCentralEnrichedSingMap_vertexRep (p m : ℕ) (x : (K X m) _⦋0⦌) :
    (nativePositiveCentralEnrichedSingMap X p m).app _ x =
      ULift.up (SSet.yonedaEquiv (vertexParam ≫ eHomEquiv SSet.{0}
        ((LcFun p).map (rawLabel X (TopCat.toSSetObj₀Equiv x))))) := by
  let a : SM X (m+1) := TopCat.toSSetObj₀Equiv x
  have hx : SSet.yonedaEquiv (mark X a) = x := by
    rw [mark, Equiv.apply_symm_apply]
    apply ((TopCat.of (SM X (m+1))).toSSetObjEquivSet (op ⦋0⦌)).injective
    rw [Equiv.apply_symm_apply]
    ext z
    exact TopCat.toSSetObj₀Equiv_eq_toSSetObjEquivSet x z
  have h := congrArg SSet.yonedaEquiv ((Classical.choose_spec
    (nativePositiveCentralEnrichedSingMap_all_labels X p m)).1 a)
  rw [SSet.yonedaEquiv_comp, hx, vertex_val] at h
  exact h

end StableAdams.EvenPicardSpectrum.MayRectification
