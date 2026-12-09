module

public import StableAdams.AlgebraicTopology.Spectra.Sequential.StableHomotopyGroup.StableWeakEquivalence
public import StableAdams.AlgebraicTopology.SimplicialObject.Bisimplicial.Diagonal
public import StableAdams.AlgebraicTopology.ModelCategory.BousfieldFriedlander.GammaSpace.Basic
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.SimplicialObject.Bisimplicial.DiagonalHomotopyInvariance
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The homotopy categories of Γ-spaces and of spectra, and `∇` on weak equivalences

* `HoGamma`, written `Ho 𝓕[sSet_*]`, is the localization of the category `GammaSpace` of reduced
  Γ-diagrams at the BF strict weak equivalences `BFWeak` (the weak equivalences of the strict model
  `bfModel`: objectwise Kan–Quillen weak equivalences);
* `HoSpectra`, written `Ho(Spe)`, is the localization of simplicial spectra at the
  Bousfield–Friedlander stable weak equivalences
  `RelativeCategoryHammocks.stableWeakEquivalences`.

`∇` sends an objectwise weak equivalence to a level weak equivalence
(`nabla_isLevelWeakEquivalence`): at level `n` the map `∇(φ)ₙ` is the diagonal of the
bisimplicial map `B(Sⁿₖ)_• → B'(Sⁿₖ)_•` (`toSSet_map_nablaLevelMap`), which is a weak equivalence
in every outer degree `k`, so the bisimplicial diagonal lemma
(`Diagonal.diag_weakEquivalence_of_levelwise`) applies. Level weak equivalences are stable
(`RelativeCategoryHammocks.levelWeak_le_stableWeak`).
-/

open CategoryTheory MorphismProperty

universe u

namespace StableAdams.GammaSpaceHomotopyTheory.SegalSpectrification

open GammaSpace StableAdams.SectionedFibrationClassification.BFGamma Bisimplicial

/-- The underlying map of `∇(φ)ₙ` is the diagonal of the bisimplicial map `B(Sⁿₖ) → B'(Sⁿₖ)`. -/
lemma toSSet_map_nablaLevelMap {B B' : GammaSpace.{u}} (φ : B ⟶ B') (n : ℕ) :
    PtSSet.toSSet.map (nablaLevelMap φ n) =
      diag.map (Functor.whiskerLeft (sphere n) (Functor.whiskerRight φ.hom PtSSet.toSSet)) :=
  rfl

/-- `∇` sends an objectwise weak equivalence to a level weak equivalence of spectra. -/
theorem nabla_isLevelWeakEquivalence {B B' : GammaSpace.{u}} (φ : B ⟶ B')
    (hφ : ∀ S : FinPt, SSetW.IsWeakEquivalence (PtSSet.toSSet.map (φ.hom.app S))) :
    Spectrum.IsLevelWeakEquivalence (nablaFunctor.map φ) := fun n => by
  change SSetW.IsWeakEquivalence (PtSSet.toSSet.map (nablaLevelMap φ n))
  rw [toSSet_map_nablaLevelMap]
  exact Diagonal.diag_weakEquivalence_of_levelwise _ fun k => hφ _

/-- `Ho 𝓕[sSet_*]`: the localization of Γ-spaces at the BF strict weak equivalences. -/
abbrev HoGamma := (BFWeak.{u}).Localization

/-- `Ho(Spe)`: the localization of simplicial spectra at the stable weak equivalences. -/
abbrev HoSpectra := (RelativeCategoryHammocks.stableWeakEquivalences.{u}).Localization

end StableAdams.GammaSpaceHomotopyTheory.SegalSpectrification
