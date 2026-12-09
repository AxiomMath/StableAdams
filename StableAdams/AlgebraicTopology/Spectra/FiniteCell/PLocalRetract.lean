module

public import StableAdams.AlgebraicTopology.Localization.StableHomotopyCategory.CoefficientHomology
public import StableAdams.AlgebraicTopology.Picard.InvertibleSpectra.SphereHomology
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.ModelStructure.LeftBousfieldLocalization
import StableAdams.AlgebraicTopology.Spectra.Homology.LongExactSequence.BoundaryNaturality
import StableAdams.AlgebraicTopology.Localization.SymmetricSpectra.LocalSphere
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Homology of retracts presented in `H`

* `locUnitH p X`: the class in `H` of the actual central unit `η_X : X ⟶ Lc p X`;
* `hH K n φ`: the homology `H_n(-; K)` of a map `φ : [QX] ⟶ [QY]` of `H`, through `hat`; it is
  functorial (`hH_comp`) and is the induced map on a point-set map (`hH_qmap`);
* **`locRetract_hom_injective`**: for a `p`-local coefficient ring `A`, if `i : [QX] ⟶ [Q Lc E]`
  and `r : [Q Lc E] ⟶ [Q Lc X]` compose to `locUnitH p X`, then `i` is injective on `H_n(-; A)`.
-/

open CategoryTheory Limits MonoidalCategory MorphismProperty HomotopicalAlgebra MonObj

set_option backward.isDefEq.respectTransparency false

attribute [-instance] CategoryTheory.catToReflQuiver

noncomputable section

namespace StableAdams.PLocalPicardGroup.InvertibleSpectra

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymStab StableAdams.ConnectiveComplexKTheory.SymStab StableAdams.ConnectiveComplexKTheory.ModStab
open StableAdams.SectionedFibrationClassification.CWedge StableAdams.AlgebraicPermutativeCategories.CoefProduct StableAdams.AlgebraicPermutativeCategories.CoefProduct.Ho StableAdams.AlgebraicPermutativeCategories.CoefProduct.CofBdry
open StableAdams.SectionedFibrationClassification.SymSp StableAdams.SectionedFibrationClassification.SymSp.ProjLevel StableAdams.SmashingLocalization StableAdams.MonoidalStableHomotopyCategory
open StableAdams.SymmetricMonoidalLocalization.CentralMonoidal StableAdams.SymmetricMonoidalLocalization.DerivedSymmetric

variable (p : ℕ)

/-- The class in `H` of the actual central unit `η_X : X ⟶ Lc p X`. -/
abbrev locUnitH (X : SymmetricSpectrum) : ob (Hom.Kq X) ⟶ ob (Hom.Kq (Lc p X)) :=
  cofibrantToMonoidalHo.map (Hom.qmap (centralUnit p X))

variable {p}

variable (p)

variable {p}

/-! ### Homology of `H`-maps between replacements -/

variable (K : SymmetricSpectrum) [MonObj K]

/-- Homology of a map `[QX] ⟶ [QY]` of `H`, through `hat`. -/
def hH (n : ℤ) {X Y : SymmetricSpectrum} (φ : ob (Hom.Kq X) ⟶ ob (Hom.Kq Y)) : Hom.hom K n X → Hom.hom K n Y :=
  fun x => (hatE K n Y).symm (pmap n (ob (Hom.Kq K) ◁ φ) (hatE K n X x))

theorem hH_comp (n : ℤ) {X Y Z : SymmetricSpectrum} (φ : ob (Hom.Kq X) ⟶ ob (Hom.Kq Y))
    (ψ : ob (Hom.Kq Y) ⟶ ob (Hom.Kq Z)) (x : Hom.hom K n X) : hH K n ψ (hH K n φ x) = hH K n (φ ≫ ψ) x := by
  unfold hH
  rw [AddEquiv.apply_symm_apply, ← pmap_comp, ← MonoidalCategory.whiskerLeft_comp]

/-- On a point-set map, `hH` is the induced map. -/
theorem hH_qmap (n : ℤ) {X Y : SymmetricSpectrum} (f : X ⟶ Y) (x : Hom.hom K n X) :
    hH K n (cofibrantToMonoidalHo.map (Hom.qmap f)) x = Hom.hmapAdd K n f x := by
  unfold hH
  rw [AddEquiv.symm_apply_eq]
  exact (Hom.hat_natural K n f x).symm

variable (A : Type) [CommRing A]

/-- **Homology of a local finite retract embeds into the homology of the ambient local finite cell spectrum.** -/
theorem locRetract_hom_injective (hA : PLocalCoef p A) {X E : SymmetricSpectrum}
    (i : ob (Hom.Kq X) ⟶ ob (Hom.Kq (Lc p E))) (r : ob (Hom.Kq (Lc p E)) ⟶ ob (Hom.Kq (Lc p X)))
    (hir : i ≫ r = locUnitH p X) (n : ℤ) :
    Function.Injective (hH (Spec.HA A) n i) := by
  intro x y hxy
  have h := congrArg (hH (Spec.HA A) n r) hxy
  rw [hH_comp, hH_comp, hir, hH_qmap, hH_qmap] at h
  exact (hmapA_bijective_of_WJp hA n _ (centralUnit_WJp p X)).1 h

end StableAdams.PLocalPicardGroup.InvertibleSpectra
