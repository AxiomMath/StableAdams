module

public import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.ProjectiveSpaceTorus.CommutingSquare
import all StableAdams.AlgebraicTopology.AdamsConjecture.ZeroSpace.AdamsOrbits
import all StableAdams.AlgebraicTopology.SimplicialSet.Realization.HomotopicMaps
import all StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.ProjectiveSpaceTorus.CommutingSquare
import all StableAdams.AlgebraicTopology.AdamsConjecture.ZeroSpace.ClassicalJ
import StableAdams.AlgebraicTopology.Spectra.Sequential.OmegaSpectrum.Replacement.IsOmegaSpectrum

@[expose] public section

open CategoryTheory HomotopicalAlgebra StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.Spectrum StableAdams.SequentialDerivedCoequalizer
open StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneFractureMappingTorus
open StableAdams.ArithmeticFractureSquare.ClassicalAdams.ClosedMappingTorus

noncomputable section

namespace StableAdams.PLocalStableAdamsConjecture

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
attribute [local instance] StrictSequentialSpectrumModel.StrictModel.strictModel SequentialStableModelStructure.stableModelCategory

open private representative_into_kan from StableAdams.AlgebraicTopology.AdamsConjecture.ZeroSpace.AdamsOrbits
open private realized_homotopy from StableAdams.AlgebraicTopology.SimplicialSet.Realization.HomotopicMaps
open private returnToEven returnToEven_map unitIso spaceHo from StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.ProjectiveSpaceTorus.CommutingSquare
open private zeroSSet from StableAdams.AlgebraicTopology.AdamsConjecture.ZeroSpace.ClassicalJ

variable (p q : ℕ) [Fact p.Prime] [Fact q.Prime] (hpq : p ≠ q)

private abbrev original := (homotopyOrbits (fractureAdamsOperation p q) : Spectrum.{1})
private abbrev resolved := CofibrantObject.HoCat.resolutionObj (C := Stable.{1}) (original p q)
private abbrev resolution := CofibrantObject.HoCat.pResolutionObj (C := Stable.{1}) (original p q)

private theorem resolution_weak : IsStableWeakEquivalence (resolution p q : Spectrum.Hom _ _) :=
  (StableDerivedMappingSpace.stable_weak_iff (resolution p q)).1
    ((weakEquivalence_iff (C := Stable.{1}) (resolution p q)).1 inferInstance)

private theorem resolutionZero_weak : SSetW.IsWeakEquivalence (zeroSSet.map (resolution p q)) :=
  ((TwoSidedGrothendieckInvariance.isStableWeak_iff_isLevelWeak_qMap (resolution p q)).1 (resolution_weak p q)) 0

private abbrev resolutionIso :=
  Localization.isoOfHom spaceHo SSetW.weakEquivalences (zeroSSet.map (resolution p q))
    (resolutionZero_weak p q)

private def liftToResolution : zeroSSet.obj (original p q) ⟶ zeroSSet.obj (resolved p q) := by
  let _ : SSet.KanComplex (zeroSSet.obj (resolved p q)) :=
    (OmegaSpectrumReplacement.explicit_omega_colimit_fibrancy (resolved p q)).1 0
  exact (representative_into_kan (Y := zeroSSet.obj (resolved p q)) (resolutionIso p q).inv).choose

private theorem liftToResolution_map : spaceHo.map (liftToResolution p q) = (resolutionIso p q).inv := by
  let _ : SSet.KanComplex (zeroSSet.obj (resolved p q)) :=
    (OmegaSpectrumReplacement.explicit_omega_colimit_fibrancy (resolved p q)).1 0
  exact (representative_into_kan (Y := zeroSSet.obj (resolved p q)) (resolutionIso p q).inv).choose_spec

private theorem existsClassifier :
    ∃ f : resolved p q ⟶ (evenPicardSpectrum p : Stable.{1}),
      Ho.map f = Ho.map (resolution p q) ≫ homotopyOrbitJ p q hpq := by
  let _ : IsFibrant (C := Stable.{1}) (evenPicardSpectrum p : Stable.{1}) :=
    (SequentialStableModelStructure.isFibrant_stable_iff _).2 (StableAdams.EvenPicardSpectrum.evenPicard_kanOmega p)
  exact stableHomotopyGroupMap_surjective_on_cofibrant_fibrant _ _ _

private def resolvedClassifier := (existsClassifier p q hpq).choose

private theorem resolvedClassifier_map :
    Ho.map (resolvedClassifier p q hpq) = Ho.map (resolution p q) ≫ homotopyOrbitJ p q hpq :=
  (existsClassifier p q hpq).choose_spec

/-- The original marked orbit's actual Ω zero classifier into the retained even Picard space. -/
def placOriginalOrbitOmegaToEvenPicardSimplicial : zeroSSet.obj (original p q) ⟶ StableAdams.EvenPicardSpectrum.evenPicardSpace p :=
  liftToResolution p q ≫ zeroSSet.map (resolvedClassifier p q hpq) ≫ returnToEven p

/-- The actual simplicial arrow represents exactly the named stable classifier at zero. -/
theorem placOriginalOrbitOmegaToEvenPicardSimplicial_map :
    spaceHo.map (placOriginalOrbitOmegaToEvenPicardSimplicial p q hpq) =
      (derivedZeroSpaceFacIso.app (original p q)).inv ≫
        derivedZeroSpace.map (homotopyOrbitJ p q hpq) ≫ (evenPicardZeroSpaceIso p).hom := by
  let i := resolutionIso p q
  let n := derivedZeroSpaceFacIso.app (original p q)
  let c := derivedZeroSpaceFacIso.app (resolved p q)
  let t := derivedZeroSpaceFacIso.app (evenPicardSpectrum p)
  let j := resolvedClassifier p q hpq
  have h₁ : spaceHo.map (zeroSSet.map j) = c.inv ≫ derivedZeroSpace.map (Ho.map j) ≫ t.hom := by
    have h := derivedZeroSpaceFacIso.inv.naturality j
    change spaceHo.map (zeroSSet.map j) ≫ t.inv = c.inv ≫ derivedZeroSpace.map (Ho.map j) at h
    exact ((t.comp_inv_eq).mp h).trans (Category.assoc _ _ _)
  have h₂ : c.inv ≫ derivedZeroSpace.map (Ho.map (resolution p q)) = i.hom ≫ n.inv := by
    exact (derivedZeroSpaceFacIso.inv.naturality (resolution p q)).symm
  rw [placOriginalOrbitOmegaToEvenPicardSimplicial,
    CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp,
    liftToResolution_map, returnToEven_map]
  change i.inv ≫ spaceHo.map (zeroSSet.map j) ≫ (unitIso p).inv =
    n.inv ≫ derivedZeroSpace.map (homotopyOrbitJ p q hpq) ≫ t.hom ≫ (unitIso p).inv
  rw [h₁, resolvedClassifier_map, CategoryTheory.Functor.map_comp]
  simp only [Category.assoc]
  rw [← Category.assoc c.inv, h₂]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]

/-- Realization of the right arrow on the original named Ω orbit model. -/
def placOriginalOrbitOmegaToEvenPicard :=
  (SSet.toTop.map (placOriginalOrbitOmegaToEvenPicardSimplicial p q hpq)).hom

end StableAdams.PLocalStableAdamsConjecture
