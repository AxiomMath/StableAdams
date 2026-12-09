module

public import StableAdams.AlgebraicTopology.Spectra.FiniteCell.StableHomotopyGroupEquiv
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The actual Hurewicz map along the unit `𝕊 ⟶ K`

For a monoid `K` of symmetric spectra (in particular the native `HA`, `A = R, k`) and a spectrum `E`, the Hurewicz
map is induced by the actual unit `η : 𝕊 ⟶ K` on the true groups:

`hur K n E : π_n E ≃ π_n(QE) ⟶ π_n(𝕊 ∧ QE) ⟶ π_n(K ∧ QE) = H_n(E; K)`,

the inverse of the replacement comparison, then `λ⁻¹ ≫ η ▷ QE`.

* **`hur_natural`**: natural for every map `f : E ⟶ E'` against the induced maps `hmapAdd` (`hmapA`).
-/

open CategoryTheory Limits MonoidalCategory MorphismProperty HomotopicalAlgebra MonObj

set_option backward.isDefEq.respectTransparency false

attribute [-instance] CategoryTheory.catToReflQuiver

noncomputable section

namespace StableAdams.PLocalPicardGroup.InvertibleSpectra

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymStab StableAdams.ConnectiveComplexKTheory.SymStab StableAdams.ConnectiveComplexKTheory.ModStab
open StableAdams.MonoidalStableHomotopyCategory StableAdams.SectionedFibrationClassification.CWedge StableAdams.SymmetricMonoidalLocalization.CentralMonoidal
open StableAdams.SymmetricMonoidalLocalization.DerivedSymmetric StableAdams.AlgebraicPermutativeCategories.CoefProduct StableAdams.AlgebraicPermutativeCategories.CoefProduct.Ho
open StableAdams.SectionedFibrationClassification.SymSp StableAdams.SectionedFibrationClassification.SymSp.ProjLevel

variable (K : SymmetricSpectrum) [MonObj K]

/-- The point-set unit map `QE ⟶ 𝕊 ∧ QE ⟶ K ∧ QE`. -/
abbrev hurMap (E : SymmetricSpectrum) : cofRep.obj E ⟶ K ⊗ cofRep.obj E :=
  (λ_ (cofRep.obj E)).inv ≫ η[K] ▷ cofRep.obj E

/-- **The Hurewicz map** `π_n E → H_n(E; K)` along the actual unit `η : 𝕊 ⟶ K`. -/
def hur (n : ℤ) (E : SymmetricSpectrum) : ((trueGroups n).obj E : Type) →+ Hom.hom K n E :=
  ((trueGroups n).map (hurMap K E)).hom.comp (qTrueE n E).symm.toAddMonoidHom

theorem hur_apply (n : ℤ) (E : SymmetricSpectrum) (x : ((trueGroups n).obj E : Type)) :
    hur K n E x = (trueGroups n).map (hurMap K E) ((qTrueE n E).symm x) := rfl

/-- The point-set naturality square of the unit map. -/
theorem hurMap_natural {E E' : SymmetricSpectrum} (f : E ⟶ E') :
    hurMap K E ≫ K ◁ cofRep.map f = cofRep.map f ≫ hurMap K E' := by
  unfold hurMap
  rw [Category.assoc, ← whisker_exchange, ← Category.assoc, ← Category.assoc, leftUnitor_inv_naturality]

omit [MonObj K] in
/-- The replacement comparison is natural. -/
theorem qTrueE_symm_natural (n : ℤ) {E E' : SymmetricSpectrum} (f : E ⟶ E') (x : ((trueGroups n).obj E : Type)) :
    (qTrueE n E').symm ((trueGroups n).map f x) = (trueGroups n).map (cofRep.map f) ((qTrueE n E).symm x) := by
  apply (qTrueE n E').injective
  rw [AddEquiv.apply_symm_apply]
  change _ = (trueGroups n).map (cofRepπ.app E') ((trueGroups n).map (cofRep.map f) _)
  have e : cofRep.map f ≫ cofRepπ.app E' = cofRepπ.app E ≫ f := cofRepπ.naturality f
  rw [Hom.tg_comp, e, ← Hom.tg_comp]
  change _ = (trueGroups n).map f ((qTrueE n E) ((qTrueE n E).symm x))
  rw [AddEquiv.apply_symm_apply]

/-- **Naturality of the Hurewicz map.** -/
theorem hur_natural (n : ℤ) {E E' : SymmetricSpectrum} (f : E ⟶ E') (x : ((trueGroups n).obj E : Type)) :
    Hom.hmapAdd K n f (hur K n E x) = hur K n E' ((trueGroups n).map f x) := by
  rw [hur_apply, hur_apply, qTrueE_symm_natural]
  change (trueGroups n).map (K ◁ cofRep.map f) ((trueGroups n).map (hurMap K E) _) = _
  rw [Hom.tg_comp, Hom.tg_comp, hurMap_natural]

variable (A : Type) [CommRing A]

end StableAdams.PLocalPicardGroup.InvertibleSpectra
