module

public import StableAdams.AlgebraicTopology.Spectra.Symmetric.SequentialComparison.Forget
import all StableAdams.AlgebraicTopology.EilenbergMacLane.Linearization.PointedSimplicialSet
import all TauCeti.CategoryTheory.Category.Pointed.Smash.Basic
public import StableAdams.AlgebraicTopology.EilenbergMacLane.SymmetricSpectrum.Basic
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.DayConvolutionClosed
public import StableAdams.CategoryTheory.Monoidal.Mod.RelativeTensor
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.LevelwiseLimits
import StableAdams.CategoryTheory.Monoidal.DayConvolution.Basic

@[expose] public section

open CategoryTheory MonoidalCategory
open scoped DayFunctor

noncomputable section

namespace StableAdams.EilenbergMacLaneRingSpectrum

open StableAdams.ArithmeticFractureSquare.ReducedFree StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymSp

variable (R : Type) [CommRing R]

theorem coefficient_actionAt (p q : ℕ) :
    actionAt (coefficientSpectrum R) p q =
      (sphereGeneratorNat R).app (FiniteBijection.mk p) ▷
          (coefficientSequence R).functor.obj (FiniteBijection.mk q) ≫
        Functor.LaxMonoidal.μ (coefficientFunctor R)
          (FiniteBijection.mk p) (FiniteBijection.mk q) := by
  change (DayFunctor.η SymmetricSequence.sphere (coefficientSequence R)).app
      (FiniteBijection.mk p, FiniteBijection.mk q) ≫
      ((sphereGenerator R ▷ coefficientSequence R) ≫
        (MonObj.mul : coefficientSequence R ⊗ coefficientSequence R ⟶
          coefficientSequence R)).natTrans.app _ = _
  simp only [DayFunctor.comp_natTrans, NatTrans.comp_app]
  rw [← Category.assoc]
  erw [DayFunctor.η_app_comp_whiskerRight_natTrans_app
    (sphereGenerator R) (coefficientSequence R) (FiniteBijection.mk p) (FiniteBijection.mk q)]
  rw [Category.assoc]
  erw [DayFunctor.η_app_comp_mul_natTrans_app (coefficientSequence R)
    (FiniteBijection.mk p) (FiniteBijection.mk q)]
  rfl

theorem sphere_actionAt (p q : ℕ) :
    actionAt (𝟙_ SymmetricSpectrum) p q =
      Functor.LaxMonoidal.μ SymmetricSequence.sphere.functor
        (FiniteBijection.mk p) (FiniteBijection.mk q) :=
  DayFunctor.η_app_comp_mul_natTrans_app SymmetricSequence.sphere _ _

theorem coefficient_actionAt_apply (p q : ℕ) (m : SimplexCategoryᵒᵖ)
    (x : (Sph p).right.obj m)
    (a : Lmod R (pointedLevel (Sph q) m)) :
    (actionAt (coefficientSpectrum R) p q).right.app m (PointedSSet.smashMk x a) =
      Lmap ((PointedSSet.toSimplicialPointed.map
          (actionAt (𝟙_ SymmetricSpectrum) p q)).app m)
        (pair (pointedLevel (Sph p) m) (pointedLevel (Sph q) m) (e x) a) := by
  rw [coefficient_actionAt, sphere_actionAt]
  exact rfl

end StableAdams.EilenbergMacLaneRingSpectrum
