module

public import StableAdams.AlgebraicTopology.EilenbergMacLane.SymmetricSpectrum.PiZero.VertexCoordinate
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Limits MonoidalCategory MonObj Opposite Simplicial
set_option maxHeartbeats 200000
noncomputable section
namespace StableAdams.EilenbergMacLanePiZero
open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymSp StableAdams.SectionedFibrationClassification.SymStab
open StableAdams.ConnectiveComplexKTheory.SymStab StableAdams.ConnectiveComplexKTheory.ModStab
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.MonoidGamma StableAdams.ConnectiveComplexKTheory.KGeom
open StableAdams.ConnectiveComplexKTheory.HZ StableAdams.EilenbergMacLaneRingSpectrum
attribute [-instance] CategoryTheory.catToReflQuiver

variable (R : Type) [CommRing R]

def coefficientVertexOf (r : R) : coefficientVertex R :=
 ((coefficientHRIso R).inv.f 0).app (op ⦋0⦌) (vtxM r)

theorem vertexCoordinate_of (r : R) :
 vertexCoordinate R (coefficientVertexOf R r) = r := by
 have h := congrArg (fun g => (((g.f 0).app (op ⦋0⦌)) (vtxM r))) (coefficientHRIso R).inv_hom_id
 exact congrArg (fun x : Vec R (FinPt.of 1) => x.1 1) h

def strictRepresentative (r : R) : 𝟙_ SymmetricSpectrum ⟶ coefficientSpectrum R :=
 freeZeroUnitIso.inv ≫ ((freeSpectrumAdj 0).homEquiv _ _).symm
  (fromUnit ((evSpectrum 0).obj (coefficientSpectrum R)) (coefficientVertexOf R r))

theorem strictRepresentative_adjunct (r : R) :
 (freeSpectrumAdj 0).homEquiv _ _
  (freeZeroUnitIso.hom ≫ strictRepresentative R r) =
 fromUnit ((evSpectrum 0).obj (coefficientSpectrum R)) (coefficientVertexOf R r) := by
 simp only [strictRepresentative, Iso.hom_inv_id_assoc, Equiv.apply_symm_apply]

theorem normalized_representative (r : R) :
 normalized R (cls (strictRepresentative R r)) = r := by
 rw [normalized_strict, strictRepresentative_adjunct, vert_fromUnit, vertexCoordinate_of]

theorem class_representative (a : Coef (coefficientSpectrum R)) :
 cls (strictRepresentative R (normalized R a)) = a :=
 (normalized R).injective (normalized_representative R _)

end StableAdams.EilenbergMacLanePiZero
