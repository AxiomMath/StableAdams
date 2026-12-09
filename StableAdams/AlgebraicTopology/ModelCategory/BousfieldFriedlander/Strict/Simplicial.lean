module

public import StableAdams.AlgebraicTopology.ModelCategory.BousfieldFriedlander.Strict.SimplicialEnrichment
public import StableAdams.AlgebraicTopology.ModelCategory.BousfieldFriedlander.Strict.ModelStructure
import Mathlib.Tactic.Lemma
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The strict model of sequential spectra as a `SimplicialModelData`

The strict model with its specified enrichment, tensor and cotensor is a simplicial model
category, packaged in the convention `SimplicialModelFunctionComplex.SimplicialModelData`:
the strict model `StrictSequentialSpectrumModel.StrictModel.strictModel`, the simplicial category
`SignedWordHammockDiagram.StrictSimplicial.spectrumSimplicial` (hom objects `Spectrum.mapSSet`), the functorial
factorizations `strictFact₁`, `strictFact₂`, the tensor `tensorBif` (`Spectrum.tensor`), the
cotensor `cotensorBif` (`Spectrum.cotensor`), the specified adjunction bijections, the
associativity `Spectrum.tensorAssoc` and unit `tensorUnitIso` comparisons, and SM7.
-/

open CategoryTheory Limits MorphismProperty HomotopicalAlgebra Opposite MonoidalCategory
  SimplicialCategory

universe u

namespace StableAdams.GammaSpaceHomotopyTheory.OperadicCoendMonad.StrictSimplicial

open PtSSet Spectrum RelativeCategoryHammocks.SpEnr SignedWordHammockDiagram.StrictSimplicial

attribute [local instance] StrictSequentialSpectrumModel.StrictModel.strictModel spectrumSimplicial

/-- The specified cotensor bijection `(A ⟶ B^K) ≃ (K ⟶ Map(A, B))`. -/
noncomputable def cotensorSHomEquiv (A B : Spectrum.{u}) (K : SSet.{u}) :
    (A ⟶ cotensor B K) ≃ (K ⟶ mapSSet A B) :=
  cotensorTensorEquiv.trans homEquiv

lemma cotensorSHomEquiv_K {A B : Spectrum.{u}} {K K' : SSet.{u}} (k : K' ⟶ K)
    (f : A ⟶ cotensor B K) :
    cotensorSHomEquiv A B K' (f ≫ cotensorMap B k) = k ≫ cotensorSHomEquiv A B K f := by
  change homEquiv (cotensorTensorEquiv (f ≫ cotensorMap B k)) = _
  rw [cotensorTensorEquiv_naturality]
  exact homEquiv_naturality_left k _

lemma cotensorSHomEquiv_B {A B B' : Spectrum.{u}} {K : SSet.{u}} (g : B ⟶ B')
    (f : A ⟶ cotensor B K) :
    cotensorSHomEquiv A B' K (f ≫ cotensorMapRight g K) =
      cotensorSHomEquiv A B K f ≫ mapSSetMapRight g := by
  change homEquiv (cotensorTensorEquiv (f ≫ cotensorMapRight g K)) = _
  rw [cotensorTensorEquiv_naturality_right]
  exact homEquiv_naturality_right _ g

lemma cotensorSHomEquiv_A {A A' B : Spectrum.{u}} {K : SSet.{u}} (a : A' ⟶ A)
    (f : A ⟶ cotensor B K) :
    cotensorSHomEquiv A' B K (a ≫ f) = cotensorSHomEquiv A B K f ≫ mapSSetMapLeft a := by
  change homEquiv (cotensorTensorEquiv (a ≫ f)) = _
  rw [cotensorTensorEquiv_naturality_left]
  exact homEquiv_naturality_spectrum a _

/-- **The strict simplicial model, packaged**: the strict model with its specified
enrichment `mapSSet`, tensor `tensor` and cotensor `cotensor` is a simplicial model category in
the sense of `SimplicialModelFunctionComplex.SimplicialModelData`. -/
noncomputable def simplicialModelData : SimplicialModelFunctionComplex.SimplicialModelData Spectrum.{u} where
  factCof := StrictSequentialSpectrumModel.StrictModel.strictFact₁
  factTrivCof := StrictSequentialSpectrumModel.StrictModel.strictFact₂
  tensor := tensorBif
  cotensor := cotensorBif
  tensorEquiv A B K := homEquiv
  tensorEquiv_naturality_K A B K K' k f := homEquiv_naturality_left k f
  tensorEquiv_naturality_B A B B' K g f := by
    rw [sHomFunctor_obj_map]; exact homEquiv_naturality_right f g
  tensorEquiv_naturality_A B K a f := by
    rw [sHomFunctor_map_app]; exact homEquiv_naturality_spectrum a f
  cotensorEquiv A B K := cotensorSHomEquiv A B K
  cotensorEquiv_naturality_K A B K K' k f := cotensorSHomEquiv_K k f
  cotensorEquiv_naturality_B A B B' K g f := by
    rw [sHomFunctor_obj_map]; exact cotensorSHomEquiv_B g f
  cotensorEquiv_naturality_A B K a f := by
    rw [sHomFunctor_map_app]; exact cotensorSHomEquiv_A a f
  tensorAssoc A K L := (tensorAssoc K L A).symm
  tensorUnit A := tensorUnitIso A
  tensorAssoc_naturality a K L := by
    change tensorMapLeft a (K ⊗ L) ≫ (tensorAssoc K L _).inv =
      (tensorAssoc K L _).inv ≫ tensorMapLeft (tensorMapLeft a K) L
    exact (RelativeCategoryHammocks.SpEnr.tensorAssoc_inv_naturality_spectrum a).symm
  tensorUnit_naturality a := tensorUnitIso_naturality a
  sm7 := by
    intro A A' B B' i p hi hp sq
    have hi' : IsStrictCofibration i := (cofibration_iff i).1 hi
    have hp' : IsLevelFibration p := (fibration_iff p).1 hp
    obtain ⟨h1, h2⟩ := mappingArrow' tensorSHomAdj i hi' p hp' sq
    refine ⟨h1, fun hw => h2 ?_⟩
    rcases hw with hw | hw
    · exact Or.inl ((weakEquivalence_iff i).1 hw)
    · exact Or.inr ((weakEquivalence_iff p).1 hw)

end StableAdams.GammaSpaceHomotopyTheory.OperadicCoendMonad.StrictSimplicial
