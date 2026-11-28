module

public import StableAdams.AlgebraicTopology.SphericalFibration.SelfEquivalence.LocalizedSuspensionSpectrum.Automorphism.Factorization
import all StableAdams.AlgebraicTopology.SphericalFibration.SelfEquivalence.LocalizedSuspensionSpectrum.Automorphism.Factorization
import all StableAdams.AlgebraicTopology.SphericalFibration.SelfEquivalence.LocalizedSuspensionSpectrum.Automorphism.LocalizationUnitLift
import all StableAdams.AlgebraicTopology.SphericalFibration.SelfEquivalence.LocalizedSuspensionSpectrum.Automorphism.HomotopyGroupMap
import all StableAdams.AlgebraicTopology.SphericalFibration.SelfEquivalence.StableDegree.UnitAutomorphism

@[expose] public section

open CategoryTheory Simplicial MonoidalCategory Opposite SimplicialCategory
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.SimplicialModelFunctionComplex StableAdams.SectionedFibrationClassification.Binerve StableAdams.SectionedFibrationClassification.StrPrism
open StableAdams.SmashingLocalization StableAdams.SectionedFibrationClassification.SymSp StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra
open StableAdams.ConnectiveComplexKTheory.ContData
open StableAdams.ConnectiveComplexKTheory.SymStab (centralModelStructure)

noncomputable section
namespace StableAdams.EvenPicardSpectrum.MayRectification
attribute [local instance] symSimplicial
set_option backward.isDefEq.respectTransparency false
open private Y from StableAdams.AlgebraicTopology.SphericalFibration.SelfEquivalence.LocalizedSuspensionSpectrum.Automorphism.Factorization
open private rawLabel E from StableAdams.AlgebraicTopology.SphericalFibration.SelfEquivalence.LocalizedSuspensionSpectrum.Automorphism.LocalizationUnitLift
open private raw_one from StableAdams.AlgebraicTopology.SphericalFibration.SelfEquivalence.LocalizedSuspensionSpectrum.Automorphism.HomotopyGroupMap
open private constantLabel_mul from StableAdams.AlgebraicTopology.SphericalFibration.SelfEquivalence.StableDegree.UnitAutomorphism
variable (X : PtSSet.{1}) [∀ U : SimplexCategoryᵒᵖ, Small.{0} ((PtSSet.toSSet.obj X).obj U)]

def nativePositiveCentralEndAutVertex (p m : ℕ) (a : SM X (m+1)) :=
  (nativePositiveCentralEnrichedSingMap X p m).app (op ⦋0⦌) (TopCat.toSSetObj₀Equiv.symm a)

private theorem readVertex (p m : ℕ) (a : SM X (m+1)) :
    nativePositiveCentralEndAutVertex X p m a =
      ULift.up ((eHomEquiv SSet.{0} ((LcFun p).map (rawLabel X a))).app _ PUnit.unit) := by
  unfold nativePositiveCentralEndAutVertex
  rw [nativePositiveCentralEnrichedSingMap_vertexRep, Equiv.apply_symm_apply]
  rfl

theorem nativePositiveCentralEndAutVertex_one (p m : ℕ) :
    letI := centralModelStructure p
    nativePositiveCentralEndAutVertex X p m 1 = lid 0 (Y X p m) := by
  letI := centralModelStructure p
  rw [readVertex, raw_one, CategoryTheory.Functor.map_id, eHomEquiv_id]
  rfl

end StableAdams.EvenPicardSpectrum.MayRectification
