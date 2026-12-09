module

public import StableAdams.AlgebraicTopology.EilenbergMacLane.Linearization.SphereSpectrum
import all Mathlib.CategoryTheory.Iso
import all Mathlib.CategoryTheory.Limits.Preserves.Basic
import all TauCeti.CategoryTheory.Category.Pointed.Smash.Basic
import all TauCeti.Topology.PathSpace.Moore
import all Mathlib.CategoryTheory.Limits.HasLimits
import all StableAdams.AlgebraicTopology.SimplicialSet.Pointed.Smash.DegreewiseComparison
public import StableAdams.AlgebraicTopology.EilenbergMacLane.SymmetricSpectrum.RingSpectrum
import StableAdams.AlgebraicTopology.EilenbergMacLane.SymmetricSpectrum.SphereAction
import StableAdams.AlgebraicTopology.Completion.AffineResolution.ReducedFreeProduct
import StableAdams.AlgebraicTopology.Spectra.Sequential.MayerVietoris.DirectedSystemTransitions

@[expose] public section

open CategoryTheory MonoidalCategory Simplicial

noncomputable section

namespace StableAdams.EilenbergMacLaneRingSpectrum

open StableAdams.ArithmeticFractureSquare.ReducedFree StableAdams.GammaSpaceHomotopyTheory.MonoidGamma StableAdams.GammaSpaceHomotopyTheory StableAdams.SegalSphereSpectrum.SphereCells
open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymSp

variable (R : Type) [CommRing R]

def nativeSigmaLinear (n : ℕ) (m : SimplexCategoryᵒᵖ) (c : ptCircle.obj m) :
    Lmod R (pointedLevel (Sph n) m) →ₗ[R] Lmod R (pointedLevel (Sph (n + 1)) m) :=
  (Lmap ((PointedSSet.toSimplicialPointed.map
      (SymmetricSequence.sphere.functor.map (ordCast n))).app m)).comp
    ((Lmap ((PointedSSet.toSimplicialPointed.map
      (actionAt (𝟙_ SymmetricSpectrum) 1 n)).app m)).comp
      (pair (pointedLevel (Sph 1) m) (pointedLevel (Sph n) m)
        (e ((ptCircleToSph1.app m).toFun c))))

theorem nativeSigmaLinear_generator (n : ℕ) (m : SimplexCategoryᵒᵖ)
    (c : ptCircle.obj m) (x : (Sph n).right.obj m) :
    nativeSigmaLinear R n m c (e x) =
      e (((symSphere.σ n).app m).toFun (PointedSmash.mk c x)) := by
  change Lmap _ (Lmap _ (pair _ _ (e _) (e x))) = _
  erw [pair_e, Lmap_e, Lmap_e]
  exact rfl

theorem coefficientSigma_apply (n : ℕ) (m : SimplexCategoryᵒᵖ)
    (c : ptCircle.obj m) (a : Lmod R (pointedLevel (Sph n) m)) :
    (((forgetSeq.obj (coefficientSpectrum R)).σ n).app m).toFun
        (PointedSmash.mk c a) = nativeSigmaLinear R n m c a := by
  change Lmap ((PointedSSet.toSimplicialPointed.map
      (SymmetricSequence.sphere.functor.map (ordCast n))).app m)
      ((actionAt (coefficientSpectrum R) 1 n).right.app m
        (PointedSSet.smashMk ((ptCircleToSph1.app m).toFun c) a)) = _
  erw [coefficient_actionAt_apply]
  rfl

theorem nativeSigmaLinear_eq (n : ℕ) (m : SimplexCategoryᵒᵖ) (c : ptCircle.obj m) :
    (Lmap (R := R) ((symSphere.σ n).app m)).comp
        (Lmap (smashSlice (ptCircle.obj m) ((symSphere.E n).obj m) c)) =
      nativeSigmaLinear R n m c := by
  apply Lmod_ext
  intro x
  change Lmap ((symSphere.σ n).app m)
      (Lmap (smashSlice (ptCircle.obj m) ((symSphere.E n).obj m) c) (e x)) =
    nativeSigmaLinear R n m c (e x)
  erw [Lmap_e, Lmap_e, nativeSigmaLinear_generator]
  rfl

def nativeLinearLevelIso (n : ℕ) :
    (linearSpectrum R symSphere).E n ≅ (forgetSeq.obj (coefficientSpectrum R)).E n :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun _ ↦ by rfl)

def nativeLinearMap : linearSpectrum R symSphere ⟶ forgetSeq.obj (coefficientSpectrum R) where
  f n := (nativeLinearLevelIso R n).hom
  comm n := by
    apply NatTrans.ext
    funext m
    apply PointedSmash.hom_ext
    intro c a
    change Lmap ((symSphere.σ n).app m)
        (Lmap (smashSlice (ptCircle.obj m) ((symSphere.E n).obj m) c) a) =
      (((forgetSeq.obj (coefficientSpectrum R)).σ n).app m).toFun (PointedSmash.mk c a)
    erw [coefficientSigma_apply]
    exact LinearMap.congr_fun (nativeSigmaLinear_eq R n m c) a

instance nativeLinearMap_isIso : IsIso (nativeLinearMap R) :=
  StablePushoutMayerVietoris.isIso_of_level _ (fun n ↦ (nativeLinearLevelIso R n).isIso_hom)

def nativeLinearIso : linearSpectrum R symSphere ≅ forgetSeq.obj (coefficientSpectrum R) :=
  asIso (nativeLinearMap R)

def coefficientHRIso : forgetSeq.obj (coefficientSpectrum R) ≅ (gammaSpace R).nabla :=
  (nativeLinearIso R).symm ≪≫
    (linearSpectrumFunctor R).mapIso segalSymIso.symm ≪≫ segalLinearIso R

theorem coefficient_unit_linear :
    forgetSeq.map (MonObj.one (X := coefficientSpectrum R)) =
      spectrumGenerator R symSphere ≫ (nativeLinearIso R).hom := by
  apply Spectrum.hom_ext
  intro n
  apply NatTrans.ext
  funext m
  apply Pointed.Hom.ext
  rfl

end StableAdams.EilenbergMacLaneRingSpectrum
