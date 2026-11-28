module

public import StableAdams.AlgebraicTopology.EilenbergMacLane.SymmetricSpectrum.PiZero.VertexCoordinate
import StableAdams.AlgebraicTopology.EilenbergMacLane.SymmetricSpectrum.PiZero.UnitClass
import StableAdams.AlgebraicTopology.Spectra.Symmetric.Free.StableClass.UnitMapVertex
import StableAdams.AlgebraicTopology.EilenbergMacLane.SymmetricSpectrum.GammaSpaceComparisonNaturality
import StableAdams.Tactic.Extensions

@[expose] public section
open CategoryTheory MonoidalCategory Opposite Simplicial
open scoped TauCeti
set_option maxHeartbeats 200000
noncomputable section
namespace StableAdams.EilenbergMacLanePiZero
open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymSp StableAdams.SectionedFibrationClassification.SymStab
open StableAdams.ConnectiveComplexKTheory.SymStab StableAdams.ConnectiveComplexKTheory.ModStab
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.MonoidGamma StableAdams.ConnectiveComplexKTheory.KGeom
open StableAdams.ConnectiveComplexKTheory.HZ StableAdams.EilenbergMacLaneRingSpectrum StableAdams.ArithmeticFractureSquare.ReducedFree
open StableAdams.SegalSphereSpectrum.SphereCells
attribute [-instance] CategoryTheory.catToReflQuiver
variable (R : Type) [CommRing R]
def coordinateLinear :
 Lmod R (pointedLevel (Sph 0) (op ⦋0⦌)) →ₗ[R] R :=
 (LinearMap.proj 1).comp
  ((finiteVecSpace R (FinPt.of 1)).subtype.comp
   ((finiteToVec R (FinPt.of 1)).comp (Lmap ((segalSymIso.inv.f 0).app (op ⦋0⦌)))))
theorem coordinateLinear_apply (x : coefficientVertex R) :
 coordinateLinear R x = vertexCoordinate R x := by
 exact congrArg (fun v : Vec R (FinPt.of 1) => v.1 1)
  (coefficientHRIso_simplex R 0 (op ⦋0⦌) x).symm
theorem vertexCoordinate_injective : Function.Injective (vertexCoordinate R) := by
 intro x y h
 have hv : ((coefficientHRIso R).hom.f 0).app (op ⦋0⦌) x =
     ((coefficientHRIso R).hom.f 0).app (op ⦋0⦌) y :=
   (coordinate_vertex R x).trans ((congrArg vtxM h).trans (coordinate_vertex R y).symm)
 have hi := congrArg (fun g => (g.f 0).app (op ⦋0⦌)) (coefficientHRIso R).hom_inv_id
 have hx := congrArg (fun g => g x) hi
 have hy := congrArg (fun g => g y) hi
 exact hx.symm.trans ((congrArg (((coefficientHRIso R).inv.f 0).app (op ⦋0⦌)) hv).trans hy)
theorem coordinate_generator_one :
 vertexCoordinate R (e (X := pointedLevel (Sph 0) (op ⦋0⦌)) (sym0One (op ⦋0⦌))) = 1 := by
 have h := normalized_strict R (MonObj.one (X := coefficientSpectrum R))
 have hv := free_unit_post_vertex (MonObj.one (X := coefficientSpectrum R))
 have h' := congrArg (vertexCoordinate R) hv
 change vertexCoordinate R
   (vertU ((freeSpectrumAdj 0).homEquiv _ _ (freeZeroUnitIso.hom ≫ MonObj.one))) =
   vertexCoordinate R (e (X := pointedLevel (Sph 0) (op ⦋0⦌)) (sym0One (op ⦋0⦌))) at h'
 exact h'.symm.trans (h.symm.trans (normalized_unit_one R))
theorem vertex_scalar_generator (x : coefficientVertex R) :
 x = vertexCoordinate R x •
   e (X := pointedLevel (Sph 0) (op ⦋0⦌)) (sym0One (op ⦋0⦌)) := by
 apply vertexCoordinate_injective R
 symm
 exact (coordinateLinear_apply R _).symm.trans
  (((coordinateLinear R).map_smul _ _).trans (by
    erw [coordinateLinear_apply, coordinate_generator_one]
    exact mul_one _))
end StableAdams.EilenbergMacLanePiZero
