module

public import StableAdams.AlgebraicTopology.Picard.PLocal.PicardGroup
public import StableAdams.AlgebraicTopology.Picard.InvertibleObjects.Grouplike
public import StableAdams.AlgebraicTopology.Picard.Spectrum.Connectivity
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The Picard group of `p`-local spectra is `π₀` of the actual Picard spectrum

* `PresMon p`, `presMon`: the components of the fibre over `⟨1⟩` of the Picard presentation of
  `pres p` (`PicardSpectrum.coreProjection`), with their component monoid;
* `presUnitsEquiv`: the multiplicative `InvertibleGroupLike.unitsEquiv`, as a `MulEquiv`;
* **`picPresEquiv`**: `PicSet p ≃*` the components of the Picard presentation;
* **`picGammaEquiv`**: `PicSet p ≃*` `π₀` of the level `⟨1⟩` of the grouplike special `Γ`-space of the actual Picard
  spectrum (`PicardSpectrum.parametrizedComponents`), with `picGammaEquiv_one`:
  the sphere goes to `1`.
-/

open CategoryTheory Limits Simplicial Opposite MorphismProperty MonoidalCategory
open StableAdams.SectionedFibrationClassification StableAdams.GammaSpaceHomotopyTheory SSet

noncomputable section

namespace StableAdams.AlgebraicPermutativeCategories.PicardCore

open StableAdams.PicardGammaSpace StableAdams.SymmetricMonoidalLocalization.CentralMonoidal StableAdams.SymmetricMonoidalLocalization.DerivedSymmetric
  StableAdams.ConnectiveComplexKTheory.SymStab

variable (p : ℕ)

/-- The components of the Picard presentation over `⟨1⟩`. -/
abbrev PresMon : Type 1 :=
  (CommaRect.Eb (PicardSpectrum.coreProjection (pres p) (pres_monoidal p)) (CoCart.pt 1) : SSet.{1}).π₀

/-- The component monoid of the Picard presentation. -/
instance presMon : CommMonoid (PresMon p) :=
  InvertibleComponents.componentMonoid (PicardSpectrum.coreProjection (pres p) (pres_monoidal p))
    (InvertiblePresentation.properties (pres p) (pres_monoidal p)).1
    (InvertiblePresentation.properties (pres p) (pres_monoidal p)).2

/-- The multiplicative identification of the Picard presentation's components with the units of the core's
component monoid. -/
def presUnitsEquiv : PresMon p ≃* (CompMon p)ˣ :=
  MulEquiv.mk' (InvertibleGroupLike.unitsEquiv (InvertiblePresentation.coreProjection (pres p))
      (InvertiblePresentation.core_left (pres p) (pres_monoidal p))
      (InvertiblePresentation.core_monoidal (pres p) (pres_monoidal p)))
    (InvertibleGroupLike.unitsEquiv_mul _ _ _)

/-- **The Picard group as the components of the actual Picard presentation.** -/
def picPresEquiv : PicSet p ≃* PresMon p := (picUnitsEquiv p).trans (presUnitsEquiv p).symm

/-- **The Picard group of `p`-local spectra is `π₀` of the level `⟨1⟩` of the actual Picard `Γ`-space.** -/
def picGammaEquiv := (picPresEquiv p).trans (PicardSpectrum.parametrizedComponents (pres p) (pres_monoidal p))

theorem picGammaEquiv_one : picGammaEquiv p (picMk p ⟨𝟙_ CofSp, isPic_unit p⟩) = 1 := by
  rw [← one_mk, map_one]

end StableAdams.AlgebraicPermutativeCategories.PicardCore
