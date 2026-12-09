module

public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.CoherentAction.LocalizationCore.LoopFamily
public import StableAdams.AlgebraicTopology.SimplicialSet.KanComplex.LoopSpace.ConstantLoop
import all StableAdams.AlgebraicTopology.SphericalFibration.SelfEquivalence.LocalizedSuspensionSpectrum.Automorphism.Factorization
import all StableAdams.AlgebraicTopology.SphericalFibration.SelfEquivalence.LocalizedSuspensionSpectrum.Automorphism.LocalizationUnitLift
import all StableAdams.AlgebraicTopology.SimplicialNerve.EndomorphismBar.AutomorphismCoreAdjoint
import all StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.CoherentAction.LocalizationCore.LoopFamily
import StableAdams.AlgebraicTopology.SimplicialNerve.EndomorphismBar.SuspensionUnit
import StableAdams.AlgebraicTopology.SphericalFibration.SelfEquivalence.LocalizedSuspensionSpectrum.Automorphism.IdentityVertex

@[expose] public section

open CategoryTheory MonoidalCategory Simplicial Opposite SSet
open StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.Binerve StableAdams.SectionedFibrationClassification.FreeChain StableAdams.SectionedFibrationClassification.StrPrism
open StableAdams.SectionedFibrationClassification.Core StableAdams.SectionedFibrationClassification.MappingSpace
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.SimplicialModelFunctionComplex StableAdams.SmashingLocalization StableAdams.SectionedFibrationClassification.SymSp
open StableAdams.ConnectiveComplexKTheory.SymStab (centralModelStructure)
open StableAdams.PLocalStableAdamsConjecture.CoherentEndBar

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace StableAdams.EvenPicardSpectrum.MayRectification

open private Y from StableAdams.AlgebraicTopology.SphericalFibration.SelfEquivalence.LocalizedSuspensionSpectrum.Automorphism.Factorization
open private K from StableAdams.AlgebraicTopology.SphericalFibration.SelfEquivalence.LocalizedSuspensionSpectrum.Automorphism.LocalizationUnitLift
open private j z from StableAdams.AlgebraicTopology.SimplicialNerve.EndomorphismBar.AutomorphismCoreAdjoint
open private O kan qcat from StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.CoherentAction.LocalizationCore.LoopFamily
attribute [local instance] symSimplicial

variable (X : PtSSet.{1}) [∀ U : SimplexCategoryᵒᵖ, Small.{0} ((PtSSet.toSSet.obj X).obj U)]

/-- The actual marked vertex for the central localization of the positive-rank sphere. -/
def nativePositiveCentralCoreVertex (p m : ℕ) :=
  letI := centralModelStructure p
  let B : O p := Y X p m
  letI := kan p B B
  letI := qcat p
  z B

private abbrev sourceMark (m : ℕ) : (K X m) _⦋0⦌ :=
  TopCat.toSSetObj₀Equiv.symm 1

set_option maxHeartbeats 1200000 in
/-- The geometric identity label gives the constant cylinder in the actual core. -/
theorem nativePositiveCentralCoreLoopFamily_mark (p m : ℕ) :
    (nativePositiveCentralCoreLoopFamily X p m).app _ (sourceMark X m) =
      fmapLoopMark (nativePositiveCentralCoreVertex X p m) := by
  let := centralModelStructure p
  let B : O p := Y X p m
  let := kan p B B
  let := qcat p
  let a := (nativePositiveCentralEnrichedEndAutFactor X p m).app _ (sourceMark X m)
  have ha : a = lid 0 (endAutObj B) := by
    apply Subtype.ext
    change (nativePositiveCentralEnrichedSingMap X p m).app _ (sourceMark X m) = lid 0 B
    exact nativePositiveCentralEndAutVertex_one X p m
  apply Subtype.ext
  change ((endSuspAdj (endAutObj B) (j B)).app _
    ((endHomIsoOneString (endAutObj B)).hom.app _ a)).1 = SSet.const (z B)
  rw [ha]
  exact endSuspAdj_unit (endAutObj B) (j B)

end StableAdams.EvenPicardSpectrum.MayRectification
