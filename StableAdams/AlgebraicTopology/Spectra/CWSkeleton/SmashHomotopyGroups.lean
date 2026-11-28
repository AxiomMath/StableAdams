module

public import StableAdams.AlgebraicTopology.Picard.InvertibleSpectra.SphereHomology
public import StableAdams.AlgebraicTopology.Spectra.CWSkeleton.SmashWeakEquivalence
public import StableAdams.AlgebraicTopology.Spectra.CWSkeleton.SingularCofiber
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Homotopy groups along stable equivalences of cofibrant spectra

* **`pW`**: `π_q` along a stable equivalence of cofibrant spectra, as an additive equivalence;
* **`pSm`**: the case of `E ◁ F₀ f` for a pointed weak equivalence `f` of simplicial sets;
* `cofHom_id`: `cofHom` of the identity is the identity.
-/

open CategoryTheory Limits MonoidalCategory Simplicial Topology Set
open StableAdams.RetractiveCofiber.RetractiveSpanBar StableAdams.RetractiveCofiber.OrdinarySpanFibre
open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymSp StableAdams.SymmetricMonoidalLocalization.DerivedSymmetric
open StableAdams.PLocalPicardGroup.InvertibleSpectra HomotopicalAlgebra StableAdams.SectionedFibrationClassification.SymStab
open StableAdams.AlgebraicPermutativeCategories.CoefProduct StableAdams.AlgebraicPermutativeCategories.CoefProduct.Ho StableAdams.AlgebraicPermutativeCategories.CoefProduct.CofBdry
open scoped ZeroObject
open StableAdams.IntervalObjectMappingCone StableAdams.MonoidalStableHomotopyCategory StableAdams.SectionedFibrationClassification.CWedge

attribute [-instance] CategoryTheory.catToReflQuiver

noncomputable section

namespace StableAdams.ConnectiveComplexKTheory.CWTransport

/-- `π_q` along a stable equivalence of cofibrant spectra. -/
def pW (q : ℤ) {X Y : CofSp} (f : X.obj ⟶ Y.obj) (hf : WOmega f) : piH q (ob X) ≃+ piH q (ob Y) :=
  pE q (isoOfW (X := X) (Y := Y) f hf)

section Coprod

theorem cofHom_id (X : CofSp) : cofHom (X := X) (Y := X) (𝟙 X.obj) = 𝟙 X := by
  apply (ObjectProperty.fullyFaithfulι IsCof).map_injective
  simp only [ObjectProperty.ι_map, Hom.cofHom_hom, ObjectProperty.FullSubcategory.id_hom]

end Coprod

section Steps

variable {P Q : TopCat.{0}} {φ : P ⟶ Q} (x₀ : P) (E : CofSp)

/-- `π_q` along `E ◁ F₀ f` for a pointed weak equivalence `f`. -/
def pSm (q : ℤ) {K L : PointedSSet.{0}} (f : K ⟶ L) (w : StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence f.right) :
    piH q (ob (E ⊗ (fzF).obj K)) ≃+ piH q (ob (E ⊗ (fzF).obj L)) :=
  pW q (X := E ⊗ (fzF).obj K) (Y := E ⊗ (fzF).obj L) (E.obj ◁ (freeSpectrum 0).map f) (smash_WOmega E f w)

end Steps

end StableAdams.ConnectiveComplexKTheory.CWTransport
