module

public import StableAdams.AlgebraicTopology.Spectra.Symmetric.RingSpectrum.PiZero.ProductLevelZero
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.RingSpectrum.PiZero.Product
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.Module.CoefficientRing
import StableAdams.AlgebraicTopology.Spectra.Symmetric.RingSpectrum.PiZero.ProductClass
import StableAdams.Tactic.Extensions

@[expose] public section
open CategoryTheory MonoidalCategory Opposite Simplicial
set_option maxHeartbeats 100000
noncomputable section
namespace StableAdams.EilenbergMacLanePiZero
open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymSp StableAdams.SectionedFibrationClassification.SymStab
open StableAdams.ConnectiveComplexKTheory.ModStab
attribute [-instance] CategoryTheory.catToReflQuiver
attribute [local instance] fixedSphereComm fixedSequenceCoequalizers

theorem chart_mul_of_evaluation {K : SymmetricSpectrum} [MonObj K]
 {A : Type} [Mul A]
 (n : Coef K → A)
 (c : ((ev0.obj K).right.obj (op ⦋0⦌)) → A)
 (m : ((ev0.obj K).right.obj (op ⦋0⦌)) →
  ((ev0.obj K).right.obj (op ⦋0⦌)) → ((ev0.obj K).right.obj (op ⦋0⦌)))
 (hn : ∀ (f : 𝟙_ SymmetricSpectrum ⟶ K),
  n (cls f) = c (vertU (Functor.LaxMonoidal.ε ev0 ≫ ev0.map f)))
 (hv : ∀ (g f : 𝟙_ SymmetricSpectrum ⟶ K),
  vertU (Functor.LaxMonoidal.ε ev0 ≫
   ev0.map (productWith fixedSphereComm fixedSequenceCoequalizers g f)) =
  m (vertU (Functor.LaxMonoidal.ε ev0 ≫ ev0.map g))
   (vertU (Functor.LaxMonoidal.ε ev0 ≫ ev0.map f)))
 (hm : ∀ x y, c (m x y) = c x * c y)
 (g f : 𝟙_ SymmetricSpectrum ⟶ K) :
 n (cls g * cls f) = n (cls g) * n (cls f) :=
 (congrArg n (coef_mul_productWith fixedSphereComm fixedSequenceCoequalizers g f)).trans
  ((hn (productWith fixedSphereComm fixedSequenceCoequalizers g f)).trans
   ((congrArg c (hv g f)).trans
    ((hm _ _).trans (congrArg₂ (fun x y : A => x * y) (hn g).symm (hn f).symm))))

end StableAdams.EilenbergMacLanePiZero
