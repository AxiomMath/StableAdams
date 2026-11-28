module

public import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableHomotopyGroup.MappingSpaceComponents
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableHomotopyGroup.SphereShiftLevelGroup
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.Free.SuspensionShift.SphereInverse
public import StableAdams.AlgebraicTopology.Spectra.Coproduct.Symmetric
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.Module.DerivedFreeAdjunctionAllObjects
public import StableAdams.AlgebraicTopology.Spectra.Sequential.OmegaSpectrum.Replacement.UnitStableEquivalence
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.Factorization
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableEquivalence.TwoOutOfThree
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.Fibration.LevelKanTarget
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Maps out of the sphere in the stable homotopy category are the true `π₀`

* `sphereA = F₂S²` and the stable equivalence `sphereW : F₂S² ⟶ 𝟙` (`F₂S² ≅ F₂S⁰ ⊗ F₀S²`, `sphShift 2`);
* `zeroStageEquiv`: for an `Ω`-spectrum, `π₂|Z₂|` is the sequential `π₀` (stage `0` of the stable diagram,
  `bijective_colimit_ι_of_isOmegaSpectrum`);
* **`sphereHomEquivTrue0 E`**: `(LS 𝟙 ⟶ LS E) ≃ π₀^{true} E = π₀^{seq} U (omegaRep E)` for every symmetric
  spectrum `E`: replace `𝟙` by `F₂S² ⊗ S⁰` and `E` by `omegaRep E` in the stable homotopy category, read maps as
  components of `Map(F₂S², omegaRep E)` (`hoMapEquiv`), then as `π₂` of the second level
  (`derivedSphereHGEquiv`), then as the sequential `π₀`;
* **`regularHomEquivTrue0 M`**: for every `K`-module `M`, `(LK K ⟶ LK M) ≃ π₀^{true} (U M)`
  (`derivedRegularHomEquivAll`).
-/

open CategoryTheory Limits Opposite Simplicial MonoidalCategory MorphismProperty HomotopicalAlgebra MonObj

noncomputable section

namespace StableAdams.ConnectiveComplexKTheory.ModStab

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymSp StableAdams.SectionedFibrationClassification.SymSp.ProjLevel StableAdams.SectionedFibrationClassification.SymStab
open StableAdams.ConnectiveComplexKTheory.SymStab StableAdams.SectionedFibrationClassification.CWedge

attribute [local instance] stableModelStructure

/-- `F₂S²`. -/
abbrev sphereA : SymmetricSpectrum := (freeSpectrum 2).obj (sphK 2 (𝟙_ PointedSSet.{0}))

/-- The stable equivalence `F₂S² ⟶ 𝟙`. -/
def sphereW : sphereA ⟶ 𝟙_ SymmetricSpectrum :=
  (freeSmashIso 2 (𝟙_ PointedSSet.{0}) (sphK 2 (𝟙_ PointedSSet.{0})) ≪≫
    (freeSpectrum 2).mapIso (λ_ (sphK 2 (𝟙_ PointedSSet.{0})))).inv ≫ sphShift 2

theorem sphereW_WOmega : WOmega sphereW :=
  WOmega.comp_mem _ _ (WOmega.of_iso (freeSmashIso 2 (𝟙_ PointedSSet.{0}) (sphK 2 (𝟙_ PointedSSet.{0})) ≪≫
    (freeSpectrum 2).mapIso (λ_ (sphK 2 (𝟙_ PointedSSet.{0})))).symm) (sphShift_WOmega 2)

/-- For an `Ω`-spectrum, `π₂ |Z₂|` is the sequential `π₀`. -/
def zeroStageEquiv {Z : SymmetricSpectrum} (hΩ : IsOmegaSpectrum Z) :
    HomotopyGroup (Fin 2) (StableAdams.GammaSpaceHomotopyTheory.OmegaSpectrumReplacement.rp ((forgetSeq.obj Z).E 2)).X
        (StableAdams.GammaSpaceHomotopyTheory.OmegaSpectrumReplacement.rp ((forgetSeq.obj Z).E 2)).pt ≃
      ((forgetSeq.obj Z).stableHomotopyGroup 0 : Type) :=
  Additive.ofMul.trans (Equiv.ofBijective _ (StableAdams.GammaSpaceHomotopyTheory.OmegaSpectrumReplacement.bijective_colimit_ι_of_isOmegaSpectrum hΩ 0 0))

/-- **Maps out of the sphere are the true `π₀`.** -/
def sphereHomEquivTrue0 (E : SymmetricSpectrum) :
    (LS.obj (𝟙_ SymmetricSpectrum) ⟶ LS.obj E) ≃ ((trueGroups 0).obj E : Type) :=
  haveI : IsIso (LS.map sphereW) := Localization.inverts LS (weakEquivalences SymmetricSpectrum) _ sphereW_WOmega
  haveI : IsIso (LS.map (omegaRepη.app E)) :=
    Localization.inverts LS (weakEquivalences SymmetricSpectrum) _ (omegaRepη_WOmega E)
  ((LS.mapIso (eUnit sphereA) ≪≫ asIso (LS.map sphereW)).symm.homCongr (asIso (LS.map (omegaRepη.app E)))).trans
    ((hoMapEquiv (free_cof_initial 2 _) (omegaRep_rlp E)).symm.trans
      ((derivedSphereHGEquiv 2 2 (omegaRep_levelKan E)).trans (zeroStageEquiv (omegaRep_omega E))))

variable {K : SymmetricSpectrum} [MonObj K]

/-- **Rank one, true `π₀`**: maps out of the regular module in the localized module category are the true
`π₀` of the underlying spectrum. -/
def regularHomEquivTrue0 (M : ModK K) :
    letI := modModel K
    ((LK K).obj (Mod.regular K) ⟶ (LK K).obj M) ≃ ((trueGroups 0).obj ((fgK K).obj M) : Type) :=
  letI := modModel K
  (derivedRegularHomEquivAll M).trans (sphereHomEquivTrue0 _)

end StableAdams.ConnectiveComplexKTheory.ModStab
