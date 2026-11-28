module

public import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableHomotopyGroup.SphereShiftLoop
public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.SingularSet.PiZero
public import StableAdams.Topology.Homotopy.HomotopyGroup.LoopMapWeakEquivalence
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Derived sphere-shift classes are level homotopy groups

* **`zerothIterLoopEquiv m A`**: path components of the `m`-fold loop space `Ωᵐ A` are `π_m(A)`
  (Mathlib `HomotopyGroup (Fin m)`): `m = 0` Mathlib `pi0EquivZerothHomotopy`, `m = 1` Gamma
  `pathComponentsEquiv`/`unitFinEquiv`, `m + 2` Gamma `loopShiftMulEquiv`.
* `singSSetIso A : toSSet (sing A) ≅ Sing A`.
* **`derivedSphereHGEquiv n m hZ`**: for level-Kan `Z`,
  `π₀ Map(F_nSᵐ, Z) ≃ π_m(|(U Z)_n|, *)`, the derived sphere-shift set as the `m`-th homotopy group of
  the realized `n`-th level (`derivedSphereSingEquiv`, Gamma `singularPiZeroEquiv`).
-/

open CategoryTheory Limits MonoidalCategory

namespace StableAdams.ConnectiveComplexKTheory.SymStab

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymSp StableAdams.SectionedFibrationClassification.SymSp.ProjLevel StableAdams.SectionedFibrationClassification.SymStab

noncomputable section

/-- Path components of iterated loops are homotopy groups. -/
def zerothIterLoopEquiv : (m : ℕ) → (A : StableAdams.GammaSpaceHomotopyTheory.PtTop.{0}) →
    ZerothHomotopy ((StableAdams.GammaSpaceHomotopyTheory.PtTop.iterLoopFunctor m).obj A).X ≃ HomotopyGroup (Fin m) A.X A.pt
  | 0, _ => HomotopyGroup.pi0EquivZerothHomotopy.symm
  | 1, A => (StableAdams.GammaSpaceHomotopyTheory.RelativeCategoryHammocks.LoopWeak.pathComponentsEquiv A.pt).trans
      (StableAdams.GammaSpaceHomotopyTheory.RelativeCategoryHammocks.LoopWeak.unitFinEquiv A.pt)
  | k + 2, A => (zerothIterLoopEquiv (k + 1) (StableAdams.GammaSpaceHomotopyTheory.PtTop.loop A)).trans
      (StableAdams.GammaSpaceHomotopyTheory.PuncturedCellRetraction.LoopSpaceHomotopyGroupShift.loopShiftMulEquiv k A.pt).toEquiv

/-- The singular simplicial set of a pointed space, forgetting the point. -/
def singSSetIso (A : StableAdams.GammaSpaceHomotopyTheory.PtTop.{0}) :
    StableAdams.GammaSpaceHomotopyTheory.PtSSet.toSSet.obj (StableAdams.GammaSpaceHomotopyTheory.PtTop.sing A) ≅ TopCat.toSSet.obj A.X :=
  NatIso.ofComponents (fun _ => Iso.refl _) (fun _ => rfl)

/-- **Derived sphere-shift classes are homotopy groups of realized levels.** -/
def derivedSphereHGEquiv (n m : ℕ) {Z : SymmetricSpectrum} (hZ : IsLevelKan Z) :
    SSet.π₀ ((MapG.obj (Opposite.op ((freeSpectrum n).obj (sphK m (𝟙_ PointedSSet.{0}))))).obj Z).right ≃
      HomotopyGroup (Fin m) (StableAdams.GammaSpaceHomotopyTheory.OmegaSpectrumReplacement.rp ((forgetSeq.obj Z).E n)).X
        (StableAdams.GammaSpaceHomotopyTheory.OmegaSpectrumReplacement.rp ((forgetSeq.obj Z).E n)).pt :=
  (derivedSphereSingEquiv n m hZ).trans ((mapπ₀Equiv (singSSetIso _)).trans
    ((StableAdams.GammaSpaceHomotopyTheory.singularPiZeroEquiv _).trans (zerothIterLoopEquiv m _)))

end

end StableAdams.ConnectiveComplexKTheory.SymStab
