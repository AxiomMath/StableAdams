module

import all Mathlib.AlgebraicTopology.SingularSet
import all TauCeti.CategoryTheory.Category.Pointed.Smash.Basic
import all StableAdams.AlgebraicTopology.EilenbergMacLane.Linearization.PointedSimplicialSet
public import StableAdams.AlgebraicTopology.EilenbergMacLane.SymmetricSpectrum.PiZero.VertexProduct
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar
import StableAdams.AlgebraicTopology.Spectra.Symmetric.RingSpectrum.PiZero.ProductOne
import StableAdams.AlgebraicTopology.Spectra.Symmetric.Free.StableClass.UnitMapVertex
import StableAdams.AlgebraicTopology.EilenbergMacLane.SymmetricSpectrum.PiZero.VertexCoordinateLinear

@[expose] public section
open CategoryTheory MonoidalCategory Opposite Simplicial
open scoped TauCeti DayFunctor
set_option maxHeartbeats 200000
noncomputable section
namespace StableAdams.EilenbergMacLanePiZero
open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymSp StableAdams.SectionedFibrationClassification.SymStab
open StableAdams.EilenbergMacLaneRingSpectrum StableAdams.ArithmeticFractureSquare.ReducedFree StableAdams.SegalSphereSpectrum.SphereCells
open StableAdams.SectionedFibrationClassification.SymSp.RelSmash
attribute [-instance] CategoryTheory.catToReflQuiver
attribute [local instance] fixedSphereComm fixedSequenceCoequalizers
variable (R : Type) [CommRing R]

theorem evaluated_multiplication :
 Functor.LaxMonoidal.μ ev0 (coefficientSpectrum R) (coefficientSpectrum R) ≫
 ev0.map (MonObj.mul (X := coefficientSpectrum R)) =
 Functor.LaxMonoidal.μ (coefficientFunctor R)
  (FiniteBijection.mk 0) (FiniteBijection.mk 0) := by
 rw [ev0_μ]
 have h := congrArg (fun f => f.natTrans.app (FiniteBijection.mk 0))
  (coefficientSpectrum_mul R)
 change (relπ SymmetricSequence.sphere (coefficientSpectrum R) (coefficientSpectrum R)).natTrans.app
    (FiniteBijection.mk 0) ≫
   (MonObj.mul (X := coefficientSpectrum R)).hom.natTrans.app (FiniteBijection.mk 0) =
   (MonObj.mul (X := coefficientSequence R)).natTrans.app (FiniteBijection.mk 0) at h
 exact (Category.assoc _ _ _).trans
  ((congrArg (_ ≫ ·) h).trans (coefficient_mul_restrict R _ _))

def vertexProductLinear :
 Lmod R (pointedLevel (Sph 0) (op ⦋0⦌)) →ₗ[R]
 Lmod R (pointedLevel (Sph 0) (op ⦋0⦌)) →ₗ[R]
 Lmod R (pointedLevel (Sph 0) (op ⦋0⦌)) :=
 (pair (pointedLevel (Sph 0) (op ⦋0⦌)) (pointedLevel (Sph 0) (op ⦋0⦌))).compr₂
  (Lmap ((PointedSSet.toSimplicialPointed.map
   (Functor.LaxMonoidal.μ SymmetricSequence.sphere.functor
    (FiniteBijection.mk 0) (FiniteBijection.mk 0))).app (op ⦋0⦌)))

theorem vertexProduct_linear (x y : coefficientVertex R) :
 vertexProduct R x y = vertexProductLinear R x y := by
 unfold vertexProduct
 rw [evaluated_multiplication]
 exact rfl

theorem vertexProduct_generator :
 vertexProduct R
  (e (X := pointedLevel (Sph 0) (op ⦋0⦌)) (sym0One (op ⦋0⦌)))
  (e (X := pointedLevel (Sph 0) (op ⦋0⦌)) (sym0One (op ⦋0⦌))) =
  e (X := pointedLevel (Sph 0) (op ⦋0⦌)) (sym0One (op ⦋0⦌)) := by
 have h := native_unit_product (coefficientSpectrum R)
 have hv := (congrArg vertU (zeroAdjunct_native (MonObj.one (X := coefficientSpectrum R)))).trans
  (free_unit_post_vertex (MonObj.one (X := coefficientSpectrum R)))
 change vertU (zeroAdjunct (MonObj.one (X := coefficientSpectrum R))) =
  e (X := pointedLevel (Sph 0) (op ⦋0⦌)) (sym0One (op ⦋0⦌)) at hv
 rw [hv] at h
 exact h

theorem vertexCoordinate_product (x y : coefficientVertex R) :
 vertexCoordinate R (vertexProduct R x y) =
 vertexCoordinate R x * vertexCoordinate R y := by
 have hx := vertex_scalar_generator R x
 have hy := vertex_scalar_generator R y
 have hxy := congrArg₂ (vertexProduct R) hx hy
 rw [vertexProduct_linear, vertexProduct_linear] at hxy
 have hlin : vertexProductLinear R
   (vertexCoordinate R x • e (X := pointedLevel (Sph 0) (op ⦋0⦌)) (sym0One (op ⦋0⦌)))
   (vertexCoordinate R y • e (X := pointedLevel (Sph 0) (op ⦋0⦌)) (sym0One (op ⦋0⦌))) =
   (vertexCoordinate R x * vertexCoordinate R y) •
   vertexProductLinear R
    (e (X := pointedLevel (Sph 0) (op ⦋0⦌)) (sym0One (op ⦋0⦌)))
    (e (X := pointedLevel (Sph 0) (op ⦋0⦌)) (sym0One (op ⦋0⦌))) := by
  simp only [map_smul, LinearMap.smul_apply, smul_smul, mul_comm]
 have hg := (vertexProduct_linear R _ _).symm.trans (vertexProduct_generator R)
 exact (coordinateLinear_apply R _).symm.trans
  ((congrArg (coordinateLinear R) ((vertexProduct_linear R x y).trans
   (hxy.trans (hlin.trans (congrArg (_ • ·) hg))))).trans
   (((coordinateLinear R).map_smul _ _).trans (by
    erw [coordinateLinear_apply, coordinate_generator_one]
    exact mul_one _)))

end StableAdams.EilenbergMacLanePiZero
