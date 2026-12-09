module

public import StableAdams.AlgebraicTopology.Localization.Spectra.SuspensionSpectrum
public import StableAdams.RingTheory.Localization.Int.PositiveSubmonoid
public import StableAdams.AlgebraicTopology.Localization.SuspensionSpectrum.LocalizationTelescope.SingularCocone
public import StableAdams.AlgebraicTopology.Localization.SuspensionSpectrum.LocalizationTelescope.CGWH
import StableAdams.AlgebraicTopology.Localization.SuspensionSpectrum.SequentialColimit
import StableAdams.AlgebraicTopology.Localization.SuspensionSpectrum.LocalizationTelescope.StageInclusion
import StableAdams.AlgebraicTopology.Localization.SuspensionSpectrum.LocalizationTelescope.CGWHUnit
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The raw localization unit is a `p`-local equivalence after `F₀ ∘ Sing`

For a prime `p`, a submonoid `S ≤ Spos p` and an arbitrary raw pointed space `X : PtSp.{0}`, the map
`F₀ (Sing η) : F₀ (Sing X) ⟶ F₀ (Sing (L_S X))` is `WJp p` (**`eta_WJp`**). This is
`eta_WJp_of_successor` applied to the successor statement `StableAdams.LocalizedTwoSphere.LocalizationStages.stageIncl_WJp`.

Consequences:
* **`eta_singular_WJp`**: the same map, written as `F₀ (singular (etaHom S X))`;
* **`sigmaP_etaCGWH_isIso`**: for `A : PtCGWH.{0}`, `sigmaP p (etaCGWH S A)` is an isomorphism
  (`nativeSigma_eta_isIso`).
-/

open CategoryTheory

noncomputable section

namespace StableAdams.PLocalPicardGroup.EtaAssembly

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.ConnectiveComplexKTheory.SymStab StableAdams.SectionedFibrationClassification.SymSp
open StableAdams.ArithmeticFractureSquare.SphereDegree StableAdams.RetractiveCofiber.OrdinarySpanFibre StableAdams.ConnectiveComplexKTheory.CWTransport
open StableAdams.PLocalPicardGroup.InvertibleSpectra StableAdams.SectionedFibrationClassification.SymStab StableAdams.SectionedFibrationClassification StableAdams.ArithmeticFractureSquare.ReducedLocalization
open StableAdams.SmashingLocalization StableAdams.ConnectiveComplexKTheory.ModStab StableAdams.AlgebraicPermutativeCategories.KuSpectrumComparison

/-- **The raw localization unit is a `p`-local equivalence after `F₀ ∘ Sing`.** -/
theorem eta_WJp (p : ℕ) [Fact p.Prime] (S : Submonoid ℤ)
    (hS : S ≤ StableAdams.ArithmeticFractureSquare.LocalizationCalculus.Spos p) (X : PtSp.{0}) :
    WJp p ((freeSpectrum 0).map (ptMap (pointSingMap (TopCat.ofHom (eta S X)) (eta_base S X)))) :=
  eta_WJp_of_successor p S X (StableAdams.LocalizedTwoSphere.LocalizationStages.stageIncl_WJp S p hS X)

/-- `eta_WJp` in the form `F₀ (singular (etaHom S X))`. -/
theorem eta_singular_WJp (p : ℕ) [Fact p.Prime] (S : Submonoid ℤ)
    (hS : S ≤ StableAdams.ArithmeticFractureSquare.LocalizationCalculus.Spos p) (X : PtSp.{0}) :
    WJp p ((freeSpectrum 0).map (StableAdams.LocalizationTelescopeStages.singular.map (etaHom S X))) :=
  eta_WJp p S hS X

/-- **`sigmaP p` inverts the CGWH localization unit.** -/
theorem sigmaP_etaCGWH_isIso (p : ℕ) [Fact p.Prime] (S : Submonoid ℤ)
    (hS : S ≤ StableAdams.ArithmeticFractureSquare.LocalizationCalculus.Spos p) (A : PtCGWH.{0}) :
    IsIso ((sigmaP p).map (StableAdams.LocalizationTelescopeStages.UnitTransport.etaCGWH S A)) :=
  StableAdams.LocalizationTelescopeStages.UnitTransport.nativeSigma_eta_isIso p S A
    (eta_singular_WJp p S hS _)

end StableAdams.PLocalPicardGroup.EtaAssembly
