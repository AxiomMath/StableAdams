module

public import StableAdams.AlgebraicTopology.Spectra.Sequential.HomotopyCoequalizer.Bar.DerivedCoequalizerIso
import StableAdams.AlgebraicTopology.ModelCategory.BousfieldFriedlander.Stable.TensorInvariance
import StableAdams.AlgebraicTopology.Spectra.Sequential.HomotopyCoequalizer.Bar.StableInvariance
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Limits StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.Spectrum StableAdams.SequentialDerivedCoequalizer
open StableAdams.SequentialMappingCone.SequentialCone StableAdams.HomotopyCoequalizerCylinder WalkingParallelPair
noncomputable section
namespace StableAdams.PLocalStableAdamsConjecture.OrbitIndex.Ray
set_option backward.isDefEq.respectTransparency false

variable {E F : Spectrum.{1}} (L R : Spectrum.tensor E interval ⟶ F)

private abbrev atEndpoint (i : Fin 2) :=
  parallelPair (tensorEndpoint E i ≫ L) (tensorEndpoint E i ≫ R)

private def endpointMap (i : Fin 2) : atEndpoint L R i ⟶ parallelPair L R :=
  parallelPairHomMk (tensorEndpoint E i) (𝟙 F) (Category.comp_id _) (Category.comp_id _)

private def endpointBarIso (i : Fin 2) :
    Ho.obj (twoArrowBarFunctor.obj (atEndpoint L R i)) ≅
      Ho.obj (twoArrowBarFunctor.obj (parallelPair L R)) :=
  Localization.isoOfHom Ho RelativeCategoryHammocks.stableWeakEquivalences _ <|
    pairBarMap_stableWeak_of_objectwise (endpointMap L R i) (by
      intro j
      cases j with
      | zero =>
        change IsStableWeakEquivalence (tensorEndpoint E i)
        apply IsStableWeakEquivalence.of_comp_left (projection_weak E)
        rw [endpoint_projection]
        exact StablePushoutMayerVietoris.isStableWeak_of_isIso (𝟙 _)
      | one => exact StablePushoutMayerVietoris.isStableWeak_of_isIso (𝟙 _))

/-- Changing the two arrows through specified spectrum homotopies preserves the pointed bar. -/
def pairBarHomotopyIso :
    Ho.obj (twoArrowBarFunctor.obj (atEndpoint L R 0)) ≅
      Ho.obj (twoArrowBarFunctor.obj (atEndpoint L R 1)) :=
  endpointBarIso L R 0 ≪≫ (endpointBarIso L R 1).symm

end StableAdams.PLocalStableAdamsConjecture.OrbitIndex.Ray
