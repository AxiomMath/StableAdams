module

public import StableAdams.AlgebraicTopology.HomotopyLimit.HomotopyPullback.FibrationBaseChange
public import StableAdams.AlgebraicTopology.Spectra.Sequential.StableHomotopyGroup.Basic
public import StableAdams.AlgebraicTopology.ModelCategory.BousfieldFriedlander.Strict.ModelStructure
import Mathlib.CategoryTheory.Limits.FunctorCategory.Finite
import StableAdams.AlgebraicTopology.Spectra.Sequential.OmegaSpectrum.Replacement.PreservesPullback
import StableAdams.AlgebraicTopology.Spectra.Sequential.StableHomotopyGroup.Functor
import StableAdams.AlgebraicTopology.Spectra.Sequential.StableHomotopyGroup.LevelFibrationPullback
import StableAdams.AlgebraicTopology.ModelCategory.BousfieldFriedlander.Stable.TensorInvariance
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Limits MorphismProperty StableAdams.GammaSpaceHomotopyTheory

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.SpectrumUniverseLift

open Spectrum

attribute [local instance] StableAdams.GammaSpaceHomotopyTheory.StrictSequentialSpectrumModel.StrictModel.strictModel

universe u

private theorem levelFibration_pullback_fst {A Z D : Spectrum.{u}}
    (a : A ⟶ D) (p : Z ⟶ D) (hp : IsLevelFibration p) :
    IsLevelFibration (pullback.fst a p) := by
  intro n
  have sq := (Spectrum.isPullback_level (IsPullback.of_hasPullback a p) n).map PtSSet.toSSet
  exact SSet.modelCategoryQuillen.J.rlp.of_isPullback sq.flip (hp n)

private theorem stableWeak_bcMap_of_levelFibration_base
    {Z Z' D A : Spectrum.{u}} {p : Z ⟶ D} {p' : Z' ⟶ D}
    (r : Z ⟶ Z') (hr : r ≫ p' = p) (hweak : IsStableWeakEquivalence r)
    (a : A ⟶ D) (ha : IsLevelFibration a) :
    IsStableWeakEquivalence (ProperModelDerivedPullback.bcMap r p' p hr a) :=
  SimplicialIndexBarEvaluation.stable_pullback_invariance_along_level_fibrations
    (ProperModelDerivedPullback.isPullback_bcMap r p' p hr a) hweak (levelFibration_pullback_fst p' a ha)

theorem stableWeak_bcMap_of_levelFibration
    {Z Z' D A A' : Spectrum.{u}} {p : Z ⟶ D} {p' : Z' ⟶ D}
    (hp : IsLevelFibration p) (hp' : IsLevelFibration p')
    (r : Z ⟶ Z') (hr : r ≫ p' = p) (hweak : IsStableWeakEquivalence r)
    (a : A ⟶ D) (b : A' ⟶ D) (i : A ⟶ A') (hi : i ≫ b = a)
    (hiweak : IsStableWeakEquivalence i) (hb : IsLevelFibration b) :
    IsStableWeakEquivalence (ProperModelDerivedPullback.bcMap r p' p hr a) := by
  let k := ProperModelDerivedPullback.bcMap r p' p hr a
  let k' := ProperModelDerivedPullback.bcMap r p' p hr b
  let j := (pullbackSymmetry p a).hom ≫ ProperModelDerivedPullback.bcMap i b a hi p ≫ (pullbackSymmetry b p).hom
  let j' := (pullbackSymmetry p' a).hom ≫ ProperModelDerivedPullback.bcMap i b a hi p' ≫ (pullbackSymmetry b p').hom
  have hj : IsStableWeakEquivalence j :=
    (StablePushoutMayerVietoris.isStableWeak_of_isIso _).comp
      ((stableWeak_bcMap_of_levelFibration_base i hi hiweak p hp).comp
        (StablePushoutMayerVietoris.isStableWeak_of_isIso _))
  have hj' : IsStableWeakEquivalence j' :=
    (StablePushoutMayerVietoris.isStableWeak_of_isIso _).comp
      ((stableWeak_bcMap_of_levelFibration_base i hi hiweak p' hp').comp
        (StablePushoutMayerVietoris.isStableWeak_of_isIso _))
  have hk' : IsStableWeakEquivalence k' :=
    stableWeak_bcMap_of_levelFibration_base r hr hweak b hb
  have comm : k ≫ j' = j ≫ k' := by
    apply pullback.hom_ext <;>
      simp only [k, k', j, j', Category.assoc, ProperModelDerivedPullback.bcMap_fst, ProperModelDerivedPullback.bcMap_fst_assoc,
        ProperModelDerivedPullback.bcMap_snd, ProperModelDerivedPullback.bcMap_snd_assoc, pullbackSymmetry_hom_comp_fst,
        pullbackSymmetry_hom_comp_fst_assoc, pullbackSymmetry_hom_comp_snd,
        pullbackSymmetry_hom_comp_snd_assoc]
  apply IsStableWeakEquivalence.of_comp_left hj'
  rw [comm]
  exact hj.comp hk'

end StableAdams.ArithmeticFractureSquare.SpectrumUniverseLift
