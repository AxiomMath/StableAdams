module

public import StableAdams.AlgebraicTopology.EilenbergMacLane.SymmetricSpectrum.PiZero.VertexProduct
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.RingSpectrum.PiZero.Product
import StableAdams.AlgebraicTopology.Spectra.Symmetric.RingSpectrum.PiZero.ProductClass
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

theorem normalized_evaluation (f : 𝟙_ SymmetricSpectrum ⟶ coefficientSpectrum R) :
 normalized R (cls f) =
 vertexCoordinate R (vertU (Functor.LaxMonoidal.ε ev0 ≫ ev0.map f)) :=
 (normalized_strict R f).trans
  (congrArg (vertexCoordinate R) (congrArg vertU (zeroAdjunct_native f)).symm)

theorem productWith_vertex_coefficient
 (g f : 𝟙_ SymmetricSpectrum ⟶ coefficientSpectrum R) :
 vertU (Functor.LaxMonoidal.ε ev0 ≫
  ev0.map (productWith fixedSphereComm fixedSequenceCoequalizers g f)) =
 vertexProduct R
  (vertU (Functor.LaxMonoidal.ε ev0 ≫ ev0.map g))
  (vertU (Functor.LaxMonoidal.ε ev0 ≫ ev0.map f)) :=
 productWith_vertex g f

end StableAdams.EilenbergMacLanePiZero
