module

public import StableAdams.AlgebraicTopology.Spectra.Sequential.HomotopyCoequalizer.Bar.HomotopyInvariance
import StableAdams.AlgebraicTopology.ModelCategory.BousfieldFriedlander.Stable.TensorInvariance
import StableAdams.AlgebraicTopology.Spectra.Sequential.HomotopyCoequalizer.Bar.StableInvariance
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Limits StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.Spectrum StableAdams.SequentialDerivedCoequalizer
open StableAdams.SequentialMappingCone.SequentialCone WalkingParallelPair
noncomputable section
namespace StableAdams.PLocalStableAdamsConjecture.OrbitIndex.Ray
set_option backward.isDefEq.respectTransparency false

private abbrev bar (X : WalkingParallelPair ⥤ Stable.{1}) := Ho.obj (twoArrowBarFunctor.obj X)

private def strictIso {X Y : WalkingParallelPair ⥤ Stable.{1}} (f : X ⟶ Y)
    (h : ∀ i, IsStableWeakEquivalence (f.app i)) : bar X ≅ bar Y :=
  Localization.isoOfHom Ho RelativeCategoryHammocks.stableWeakEquivalences _ (pairBarMap_stableWeak_of_objectwise f h)

variable {E F E' F' : Spectrum.{1}} (a b : E ⟶ F) (c d : E' ⟶ F')
  (s : E ⟶ E') (t : F ⟶ F') (hs : IsStableWeakEquivalence s) (ht : IsStableWeakEquivalence t)
  (L R : Spectrum.tensor E interval ⟶ F')
  (ha : tensorEndpoint E 0 ≫ L = a ≫ t) (hb : tensorEndpoint E 0 ≫ R = b ≫ t)
  (hc : tensorEndpoint E 1 ≫ L = s ≫ c) (hd : tensorEndpoint E 1 ≫ R = s ≫ d)

private def startMap : parallelPair a b ⟶ parallelPair (tensorEndpoint E 0 ≫ L) (tensorEndpoint E 0 ≫ R) :=
  parallelPairHomMk (𝟙 E) t (ha.symm.trans (Category.id_comp _).symm) (hb.symm.trans (Category.id_comp _).symm)

private def finishMap : parallelPair (tensorEndpoint E 1 ≫ L) (tensorEndpoint E 1 ≫ R) ⟶ parallelPair c d :=
  parallelPairHomMk s (𝟙 F') ((Category.comp_id _).trans hc) ((Category.comp_id _).trans hd)

private def startIso := strictIso (startMap a b t L R ha hb) (by
  rintro (_ | _)
  · exact StablePushoutMayerVietoris.isStableWeak_of_isIso (𝟙 E)
  · exact ht)

private def finishIso := strictIso (finishMap c d s L R hc hd) (by
  rintro (_ | _)
  · exact hs
  · exact StablePushoutMayerVietoris.isStableWeak_of_isIso (𝟙 F'))

/-- Compare actual pointed bars across an objectwise weak square with two chosen homotopies. -/
def pairBarSquareIso : bar (parallelPair a b) ≅ bar (parallelPair c d) :=
  startIso a b t ht L R ha hb ≪≫ pairBarHomotopyIso L R ≪≫ finishIso c d s hs L R hc hd

end StableAdams.PLocalStableAdamsConjecture.OrbitIndex.Ray
