module

public import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableHomotopyGroup.OmegaReplacement
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.LoopShift.Tower.SimplicialLoopTowerIso
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.Free.SuspensionShift.Iterate
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Derived sphere-shift classes are components of iterated loops

* **`sphMapIso m X : Map_*(Sᵐ, X) ≅ Ωsᵐ X`** (`Sᵐ = sphK m S⁰ = S¹ ∧ ⋯ ∧ S¹ ∧ S⁰`, inner-first port
  loops `pLoopF m`), by the internal-hom composition `IhomComp.phi` and `unitHomIso`.
* **`derivedSphereEquiv n m Z`**: `π₀ Map(F_nSᵐ, Z) ≃ π₀ Ωₛᵐ (U Z)_n`, the derived sphere-shift set as
  the components of the `m`-fold retained loop space of the `n`-th level of `U Z` (`derivedShiftEquiv`,
  `sphMapIso`, `Th`). Composed with `chi` (`Ωₛᵐ K ⟶ Sing Ωᵐ|K|`, weak for Kan `K`) this is the
  route to `π_m |(U Z)_n|`; **`derivedSphereSingEquiv`**: on level-Kan `Z`, `π₀ Map(F_nSᵐ, Z) ≃ π₀ Sing Ωᵐ|(U Z)_n|`.
-/

open CategoryTheory Limits MonoidalCategory MonoidalClosed MorphismProperty

namespace StableAdams.ConnectiveComplexKTheory.SymStab

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymSp StableAdams.SectionedFibrationClassification.SymSp.ProjLevel StableAdams.SectionedFibrationClassification.SymStab
open IhomComp

noncomputable section

attribute [-instance] CategoryTheory.catToReflQuiver

/-- `Map_*(Sᵐ, X) ≅ Ωsᵐ X`. -/
def sphMapIso : (m : ℕ) → (X : PointedSSet.{0}) →
    ((ihom (sphK m (𝟙_ PointedSSet.{0}))).obj X ≅ (pLoopF m).obj X)
  | 0, X => unitHomIso X
  | m + 1, X => (asIso (phi PointedSSet.circle (sphK m (𝟙_ PointedSSet.{0})) X)).symm ≪≫
      sphMapIso m (Ωs.obj X)

open StableAdams.ConnectiveComplexKTheory.SymStab.Qs in
/-- **`π₀ Map(F_nSᵐ, Z) ≃ π₀ Ωₛᵐ (U Z)_n`.** -/
def derivedSphereEquiv (n m : ℕ) (Z : SymmetricSpectrum) :
    SSet.π₀ ((MapG.obj (Opposite.op ((freeSpectrum n).obj (sphK m (𝟙_ PointedSSet.{0}))))).obj Z).right ≃
      SSet.π₀ (StableAdams.GammaSpaceHomotopyTheory.PtSSet.toSSet.obj (inLoop m ((forgetSeq.obj Z).E n))) :=
  (derivedShiftEquiv n _ Z).trans ((mapπ₀Equiv (underIsoRight (sphMapIso m _))).trans
    (mapπ₀Equiv (StableAdams.GammaSpaceHomotopyTheory.PtSSet.toSSet.mapIso (asIso (Th m ((evSpectrum n).obj Z))))))

open StableAdams.ConnectiveComplexKTheory.SymStab.Qs in
/-- **On a level-Kan `Z`: `π₀ Map(F_nSᵐ, Z) ≃ π₀ Sing Ωᵐ |(U Z)_n|`** (`chi`, a weak equivalence on
Kan levels, induces a bijection on components). -/
def derivedSphereSingEquiv (n m : ℕ) {Z : SymmetricSpectrum} (hZ : IsLevelKan Z) :
    SSet.π₀ ((MapG.obj (Opposite.op ((freeSpectrum n).obj (sphK m (𝟙_ PointedSSet.{0}))))).obj Z).right ≃
      SSet.π₀ (StableAdams.GammaSpaceHomotopyTheory.PtSSet.toSSet.obj (StableAdams.GammaSpaceHomotopyTheory.PtTop.sing
        ((StableAdams.GammaSpaceHomotopyTheory.PtTop.iterLoopFunctor m).obj (StableAdams.GammaSpaceHomotopyTheory.OmegaSpectrumReplacement.rp ((forgetSeq.obj Z).E n))))) :=
  (derivedSphereEquiv n m Z).trans (Equiv.ofBijective _ (
    haveI : SSet.KanComplex (StableAdams.GammaSpaceHomotopyTheory.PtSSet.toSSet.obj ((forgetSeq.obj Z).E n)) :=
      kanComplex_of_isLevelKan hZ n
    StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence.bijective_mapπ₀ (chi_weak m ((forgetSeq.obj Z).E n))))

end

end StableAdams.ConnectiveComplexKTheory.SymStab
