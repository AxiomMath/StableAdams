module

public import StableAdams.AlgebraicTopology.Spectra.Symmetric.RingSpectrum.PiZero.ProductLevelZero
public import StableAdams.AlgebraicTopology.EilenbergMacLane.SymmetricSpectrum.PiZero.AddEquiv
import StableAdams.AlgebraicTopology.Spectra.Symmetric.RingSpectrum.PiZero.MulOfVertexEvaluation
import StableAdams.AlgebraicTopology.EilenbergMacLane.SymmetricSpectrum.PiZero.ProductEvaluation
import StableAdams.AlgebraicTopology.EilenbergMacLane.SymmetricSpectrum.PiZero.VertexProductLinear
import StableAdams.AlgebraicTopology.EilenbergMacLane.SymmetricSpectrum.PiZero.ClassRepresentative
import StableAdams.AlgebraicTopology.EilenbergMacLane.SymmetricSpectrum.PiZero.UnitClass
import StableAdams.Tactic.Extensions

@[expose] public section
open CategoryTheory MonoidalCategory Opposite Simplicial
set_option maxHeartbeats 200000
noncomputable section
namespace StableAdams.EilenbergMacLanePiZero
open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymSp StableAdams.SectionedFibrationClassification.SymStab
open StableAdams.ConnectiveComplexKTheory.SymStab StableAdams.ConnectiveComplexKTheory.ModStab StableAdams.EilenbergMacLaneRingSpectrum
open StableAdams.SectionedFibrationClassification.CWedge
attribute [-instance] CategoryTheory.catToReflQuiver
attribute [local instance] fixedSphereComm fixedSequenceCoequalizers
variable (R : Type) [CommRing R]

theorem normalized_mul_strict
 (g f : 𝟙_ SymmetricSpectrum ⟶ coefficientSpectrum R) :
 normalized R (cls g * cls f) = normalized R (cls g) * normalized R (cls f) :=
 chart_mul_of_evaluation (K := coefficientSpectrum R) (A := R)
  (normalized R) (vertexCoordinate R) (vertexProduct R)
  (normalized_evaluation R) (productWith_vertex_coefficient R)
  (vertexCoordinate_product R) g f

theorem normalized_mul (a b : Coef (coefficientSpectrum R)) :
 normalized R (a * b) = normalized R a * normalized R b := by
 have ha := class_representative R a
 have hb := class_representative R b
 have h := normalized_mul_strict R
  (strictRepresentative R (normalized R a)) (strictRepresentative R (normalized R b))
 have hi := congrArg (normalized R) (congrArg₂ (fun x y : Coef (coefficientSpectrum R) => x * y) ha hb)
 have ho := congrArg₂ (fun x y : R => x * y) (congrArg (normalized R) ha) (congrArg (normalized R) hb)
 exact hi.symm.trans (h.trans ho)

def coefficientRingEquiv : Coef (coefficientSpectrum R) ≃+* R where
 toEquiv := (normalized R).toEquiv
 map_mul' := normalized_mul R
 map_add' := (normalized R).map_add

theorem coefficientRingEquiv_apply (a : Coef (coefficientSpectrum R)) :
 coefficientRingEquiv R a = normalized R a := rfl

theorem coefficientRingEquiv_toAddEquiv :
 (coefficientRingEquiv R).toAddEquiv = normalized R := rfl

theorem coefficientRingEquiv_unit :
 coefficientRingEquiv R (unitClass (coefficientSpectrum R)) = 1 :=
 normalized_unit_one R

theorem coefficientRingEquiv_quotient (p : ℕ) [Fact p.Prime]
 (x : Coef (coefficientSpectrum (StableAdams.ArithmeticFractureSquare.PLocal.R p))) :
 coefficientRingEquiv (ZMod p) ((trueGroups 0).map (coefficientQuotient p) x) =
 residueHom p (coefficientRingEquiv (StableAdams.ArithmeticFractureSquare.PLocal.R p) x) :=
 normalized_quotient p x

end StableAdams.EilenbergMacLanePiZero
