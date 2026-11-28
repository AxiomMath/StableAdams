module

public import StableAdams.AlgebraicTopology.Spectra.Symmetric.RingSpectrum.PiZero.ProductLevelZero
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.MappingSpace.Whitehead
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.EilenbergMacLane.SymmetricSpectrum.PiZero.VertexProduct
import StableAdams.Tactic.Extensions

@[expose] public section
open CategoryTheory MonoidalCategory Opposite Simplicial
set_option maxHeartbeats 200000
noncomputable section
namespace StableAdams.EilenbergMacLanePiZero
open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymSp StableAdams.SectionedFibrationClassification.SymStab
attribute [-instance] CategoryTheory.catToReflQuiver
attribute [local instance] fixedSphereComm fixedSequenceCoequalizers

theorem unit_tensor_product {C : Type*} [Category C] [MonoidalCategory C]
 (K : C) [MonObj K] :
 (ρ_ (𝟙_ C)).inv ≫ (MonObj.one (X := K) ⊗ₘ MonObj.one) ≫ MonObj.mul =
 MonObj.one := by
 simp only [MonoidalCategory.tensorHom_def, Category.assoc, MonObj.mul_one,
  rightUnitor_naturality, Iso.inv_hom_id_assoc]

theorem native_unit_product (K : SymmetricSpectrum) [MonObj K] :
 (Functor.LaxMonoidal.μ ev0 K K ≫ ev0.map MonObj.mul).right.app (op ⦋0⦌)
  (PointedSSet.smashMk
   (vertU (Functor.LaxMonoidal.ε ev0 ≫ ev0.map (MonObj.one (X := K))))
   (vertU (Functor.LaxMonoidal.ε ev0 ≫ ev0.map (MonObj.one (X := K))))) =
 vertU (Functor.LaxMonoidal.ε ev0 ≫ ev0.map (MonObj.one (X := K))) := by
 exact (zeroAdjunct_product_vertex (MonObj.one (X := K)) MonObj.one).symm.trans
  (congrArg (fun f : 𝟙_ SymmetricSpectrum ⟶ K =>
    vertU (Functor.LaxMonoidal.ε ev0 ≫ ev0.map f)) (unit_tensor_product K))

end StableAdams.EilenbergMacLanePiZero
