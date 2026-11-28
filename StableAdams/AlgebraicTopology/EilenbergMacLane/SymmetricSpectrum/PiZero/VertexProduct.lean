module

public import StableAdams.AlgebraicTopology.Spectra.Symmetric.RingSpectrum.PiZero.ProductLevelZero
public import StableAdams.AlgebraicTopology.EilenbergMacLane.SymmetricSpectrum.PiZero.VertexCoordinate
import all Mathlib.AlgebraicTopology.SingularSet
import all TauCeti.CategoryTheory.Category.Pointed.Smash.Basic
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory MonoidalCategory Opposite Simplicial
set_option maxHeartbeats 200000
noncomputable section
namespace StableAdams.EilenbergMacLanePiZero
open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymSp StableAdams.SectionedFibrationClassification.SymStab
open StableAdams.ConnectiveComplexKTheory.SymStab StableAdams.ConnectiveComplexKTheory.ModStab StableAdams.EilenbergMacLaneRingSpectrum
attribute [-instance] CategoryTheory.catToReflQuiver
attribute [local instance] fixedSphereComm fixedSequenceCoequalizers

abbrev zeroAdjunct {E : SymmetricSpectrum} (f : 𝟙_ SymmetricSpectrum ⟶ E) :
 𝟙_ PointedSSet ⟶ ev0.obj E :=
 Functor.LaxMonoidal.ε ev0 ≫ ev0.map f

theorem zeroAdjunct_eq {E : SymmetricSpectrum} (f : 𝟙_ SymmetricSpectrum ⟶ E) :
 zeroAdjunct f = Functor.LaxMonoidal.ε ev0 ≫ ev0.map f := rfl

theorem zeroAdjunct_native {E : SymmetricSpectrum} (f : 𝟙_ SymmetricSpectrum ⟶ E) :
 zeroAdjunct f = (freeSpectrumAdj 0).homEquiv _ E (freeZeroUnitIso.hom ≫ f) :=
 ((adj0.homEquiv_naturality_right freeZeroUnitIso.hom f).trans
  (congrArg (· ≫ ev0.map f) adj0_homEquiv_freeZeroUnitIso)).symm

theorem vertU_product {X Y Z : PointedSSet}
 (a : 𝟙_ PointedSSet ⟶ X) (b : 𝟙_ PointedSSet ⟶ Y) (m : X ⊗ Y ⟶ Z) :
 vertU ((ρ_ (𝟙_ PointedSSet)).inv ≫ (a ⊗ₘ b) ≫ m) =
 m.right.app (op ⦋0⦌) (PointedSSet.smashMk (vertU a) (vertU b)) := (rfl)

theorem zeroAdjunct_product_vertex {K : SymmetricSpectrum} [MonObj K]
 (g f : 𝟙_ SymmetricSpectrum ⟶ K) :
 vertU (Functor.LaxMonoidal.ε ev0 ≫
  ev0.map ((ρ_ (𝟙_ SymmetricSpectrum)).inv ≫ (g ⊗ₘ f) ≫ MonObj.mul)) =
 (Functor.LaxMonoidal.μ ev0 K K ≫ ev0.map MonObj.mul).right.app (op ⦋0⦌)
  (PointedSSet.smashMk (vertU (Functor.LaxMonoidal.ε ev0 ≫ ev0.map g))
   (vertU (Functor.LaxMonoidal.ε ev0 ≫ ev0.map f))) := by
 have h := native_lax_product g f
 exact (congrArg (fun a : 𝟙_ PointedSSet ⟶ ev0.obj K => vertU a) h).trans
  (vertU_product (Functor.LaxMonoidal.ε ev0 ≫ ev0.map g)
   (Functor.LaxMonoidal.ε ev0 ≫ ev0.map f)
   (Functor.LaxMonoidal.μ ev0 K K ≫ ev0.map MonObj.mul))

variable (R : Type) [CommRing R]

def vertexProduct (x y : coefficientVertex R) : coefficientVertex R :=
 (Functor.LaxMonoidal.μ ev0 (coefficientSpectrum R) (coefficientSpectrum R) ≫
  ev0.map (MonObj.mul (X := coefficientSpectrum R))).right.app (op ⦋0⦌)
  (PointedSSet.smashMk x y)

end StableAdams.EilenbergMacLanePiZero
