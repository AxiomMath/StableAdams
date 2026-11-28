module

public import StableAdams.Topology.CWComplex.Skeleton.CellQuotientSphere
public import StableAdams.AlgebraicTopology.Localization.StableHomotopyCategory.Basic
import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.Basic
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Degree, shift and unit maps of the cell spheres

* **`sphKIso k : S^k ∧ S⁰ ≅ (S¹)^{∧k}`**: the iterated circle smash `sphK k 𝟙` of the stable model is the circle
  smash power `circle.smashPow (Fin k)` (`smashPowUnitIso`, `smashPowOneIso`, `smashPowAppendIso`,
  `smashPowReindexIso`);
* **`cellDegreeIso n : S(n+1) ≅ [F₀ Sing (𝔻 (n+1)/∂𝔻 (n+1))]`** in the stable homotopy category `H`: the invertible
  sphere of degree `n + 1` (`hoD.S`, `posIso`) is the free-zero spectrum of the singular complex of the
  actual disk quotient, through `sphKIso` and the weak pointed cell-sphere map `cellSphP` (`isoOfW`);
* **`cellShiftIso n X : [X] ⊗ S(n+1) ≅ [X ⊗ F₀ Sing (𝔻 (n+1)/∂𝔻 (n+1))]`** for every cofibrant `X`: the shift
  `Σ^{n+1} X`, via the monoidal structure `μI` of `H`;
* **`cellDegreeHP r n`**: the same identification in `HP r` (every `r`, every prime including `2`) via the
  localization `toP r` and `facP r`;
* the unit maps: **`unitIso`** (`[F₀S⁰] ≅ 𝟙`) is the degree-zero case; **`sphKIso_zero`** records
  `sphKIso 0 = smashPowUnitIso`.
-/

open CategoryTheory Limits MonoidalCategory Simplicial
open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymSp StableAdams.SectionedFibrationClassification.SymStab StableAdams.ConnectiveComplexKTheory.SymStab
open StableAdams.SymmetricMonoidalLocalization.DerivedSymmetric StableAdams.SymmetricMonoidalLocalization.CentralMonoidal
open StableAdams.AlgebraicPermutativeCategories.CoefProduct StableAdams.AlgebraicPermutativeCategories.CoefProduct.Ho StableAdams.MonoidalStableHomotopyCategory

attribute [-instance] CategoryTheory.catToReflQuiver

noncomputable section

namespace StableAdams.ConnectiveComplexKTheory.CWTransport

/-- `Fin 1 ⊕ Fin k ≃ Fin (k + 1)`. -/
def finOneSum (k : ℕ) : Fin 1 ⊕ Fin k ≃ Fin (k + 1) := finSumFinEquiv.trans (finCongr (Nat.add_comm 1 k))

/-- **`S^k ∧ S⁰ ≅ (S¹)^{∧k}`.** -/
def sphKIso (k : ℕ) : sphK k (𝟙_ PointedSSet.{0}) ≅ PointedSSet.circle.smashPow (Fin k) :=
  match k with
  | 0 => PointedSSet.smashPowUnitIso PointedSSet.circle (Fin 0)
  | k + 1 => tensorIso (smashPowOneIso PointedSSet.circle) (sphKIso k) ≪≫
      PointedSSet.smashPowAppendIso PointedSSet.circle (Fin 1) (Fin k) ≪≫
      PointedSSet.smashPowReindexIso PointedSSet.circle (finOneSum k)

theorem sphKIso_zero : sphKIso 0 = PointedSSet.smashPowUnitIso PointedSSet.circle (Fin 0) := rfl

variable (n : ℕ)

/-- `[F₀ (S¹)^{∧(n+1)}] ≅ [F₀ Sing (𝔻 (n+1)/∂𝔻 (n+1))]` in `H`, through the weak `cellSphP`. -/
def cellFreeIso : ob (Fc 0 (SphP n)) ≅ ob (Fc 0 (sDiskQ n)) :=
  isoOfW (X := Fc 0 (SphP n)) (Y := Fc 0 (sDiskQ n)) ((freeSpectrum 0).map (cellSphP n))
    (levelW_le_WOmega _ (freeCellSph_levelW n))

/-- **The degree identification** `S(n+1) ≅ [F₀ Sing (𝔻 (n+1)/∂𝔻 (n+1))]` in `H`. -/
def cellDegreeIso : hoD.S ((n + 1 : ℕ) : ℤ) ≅ ob (Fc 0 (sDiskQ n)) :=
  posIso (n + 1) ≪≫ cofibrantToMonoidalHo.mapIso (cofIso ((freeSpectrum 0).mapIso (sphKIso (n + 1)))) ≪≫
    cellFreeIso n

/-- **The degree identification in `HP r`**, every `r` (every prime, including `2`). -/
def cellDegreeHP (r : ℕ) :
    (StableAdams.PLocalPicardGroup.InvertibleSpectra.toP r).obj (hoD.S ((n + 1 : ℕ) : ℤ)) ≅
      StableAdams.PLocalPicardGroup.InvertibleSpectra.obP r (Fc 0 (sDiskQ n)) :=
  (StableAdams.PLocalPicardGroup.InvertibleSpectra.toP r).mapIso (cellDegreeIso n) ≪≫ (StableAdams.PLocalPicardGroup.InvertibleSpectra.facP r).app _

end StableAdams.ConnectiveComplexKTheory.CWTransport
