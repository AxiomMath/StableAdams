module

public import StableAdams.AlgebraicTopology.Spectra.Symmetric.RingSpectrum.PiZero.Product
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.RingSpectrum.PiZero.ProductLevelZero
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.Module.CoefficientRing
import StableAdams.AlgebraicTopology.EilenbergMacLane.SymmetricSpectrum.PiZero.VertexProduct
import StableAdams.Tactic.Extensions

@[expose] public section
open CategoryTheory Limits MonoidalCategory Opposite Simplicial
set_option maxHeartbeats 200000
noncomputable section
namespace StableAdams.EilenbergMacLanePiZero
open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymSp StableAdams.SectionedFibrationClassification.SymStab
open StableAdams.ConnectiveComplexKTheory.ModStab
attribute [-instance] CategoryTheory.catToReflQuiver

theorem coef_mul_productWith
 (c : IsCommMonObj SymmetricSequence.sphere)
 (h : HasCoequalizers SymmetricSequence.{0})
 {K : SymmetricSpectrum} [MonObj K]
 (g f : 𝟙_ SymmetricSpectrum ⟶ K) :
 cls g * cls f = cls (productWith c h g f) :=
 (coef_mul_strict g f).trans
  (congrArg cls (productWith_independent inferInstance c inferInstance h g f))

attribute [local instance] fixedSphereComm fixedSequenceCoequalizers

theorem productWith_fixed {K : SymmetricSpectrum} [MonObj K]
 (g f : 𝟙_ SymmetricSpectrum ⟶ K) :
 productWith fixedSphereComm fixedSequenceCoequalizers g f =
 (ρ_ (𝟙_ SymmetricSpectrum)).inv ≫ (g ⊗ₘ f) ≫ MonObj.mul := rfl

theorem productWith_vertex {K : SymmetricSpectrum} [MonObj K]
 (g f : 𝟙_ SymmetricSpectrum ⟶ K) :
 vertU (Functor.LaxMonoidal.ε ev0 ≫
  ev0.map (productWith fixedSphereComm fixedSequenceCoequalizers g f)) =
 (Functor.LaxMonoidal.μ ev0 K K ≫ ev0.map MonObj.mul).right.app (op ⦋0⦌)
  (PointedSSet.smashMk (vertU (Functor.LaxMonoidal.ε ev0 ≫ ev0.map g))
   (vertU (Functor.LaxMonoidal.ε ev0 ≫ ev0.map f))) :=
 (congrArg (fun a : 𝟙_ SymmetricSpectrum ⟶ K =>
   vertU (Functor.LaxMonoidal.ε ev0 ≫ ev0.map a)) (productWith_fixed g f)).trans
  (zeroAdjunct_product_vertex g f)

end StableAdams.EilenbergMacLanePiZero
