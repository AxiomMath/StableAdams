module

public import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableHomotopyGroup.SphereShiftLevelGroup
import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableHomotopyGroup.SphereShiftLoopNaturality
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Naturality of the derived sphere-shift homotopy groups

* **`zerothIterLoopEquiv_natural`**: `π₀ Ωᵐ A ≃ π_m(A)` is natural in based maps (Gamma
  `pathComponentsEquiv_natural`, `unitFinEquiv_natural`, `loopShiftMulEquiv_natural`).
* `singSSetIso_natural`.
* **`derivedSphereHGEquiv_natural`**: for level-Kan `Z, Z'` and `g : Z ⟶ Z'`, the identification
  `π₀ Map(F_nSᵐ, Z) ≃ π_m(|(U Z)_n|, *)` carries `π₀ Map(F_nSᵐ, g)` to `π_m(|(U g)_n|)`.
-/

open CategoryTheory Limits MonoidalCategory

namespace StableAdams.ConnectiveComplexKTheory.SymStab

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymSp StableAdams.SectionedFibrationClassification.SymSp.ProjLevel StableAdams.SectionedFibrationClassification.SymStab
open StableAdams.GammaSpaceHomotopyTheory.PuncturedCellRetraction.LoopSpaceHomotopyGroupShift

noncomputable section

attribute [-instance] CategoryTheory.catToReflQuiver

/-- **Naturality of `zerothIterLoopEquiv`.** -/
theorem zerothIterLoopEquiv_natural : ∀ (m : ℕ) {A B : StableAdams.GammaSpaceHomotopyTheory.PtTop.{0}} (g : A ⟶ B)
    (a : ZerothHomotopy ((StableAdams.GammaSpaceHomotopyTheory.PtTop.iterLoopFunctor m).obj A).X),
    zerothIterLoopEquiv m B (StableAdams.GammaSpaceHomotopyTheory.zerothMap ((StableAdams.GammaSpaceHomotopyTheory.PtTop.iterLoopFunctor m).map g).f a) =
      hgMap g.f g.map_pt (zerothIterLoopEquiv m A a)
  | 0, A, B, g, a => by
    induction a using Quotient.inductionOn with
    | h y => exact congrArg Quotient.mk'' (by ext t; rfl)
  | 1, A, B, g, a =>
    (congrArg (StableAdams.GammaSpaceHomotopyTheory.RelativeCategoryHammocks.LoopWeak.unitFinEquiv B.pt)
      (StableAdams.GammaSpaceHomotopyTheory.RelativeCategoryHammocks.LoopWeak.pathComponentsEquiv_natural g.f g.map_pt
        (a : ZerothHomotopy (Path A.pt A.pt)))).trans
      (StableAdams.GammaSpaceHomotopyTheory.RelativeCategoryHammocks.LoopWeak.unitFinEquiv_natural g.f g.map_pt _)
  | k + 2, A, B, g, a => by
    change loopShiftMulEquiv k B.pt (zerothIterLoopEquiv (k + 1) (StableAdams.GammaSpaceHomotopyTheory.PtTop.loop B)
        (StableAdams.GammaSpaceHomotopyTheory.zerothMap ((StableAdams.GammaSpaceHomotopyTheory.PtTop.iterLoopFunctor (k + 1)).map
          (StableAdams.GammaSpaceHomotopyTheory.PtTop.loopMap g)).f a)) = _
    rw [zerothIterLoopEquiv_natural (k + 1) (StableAdams.GammaSpaceHomotopyTheory.PtTop.loopMap g) a]
    exact loopShiftMulEquiv_natural k g.f g.map_pt _

/-- Naturality of `singSSetIso`. -/
theorem singSSetIso_natural {A B : StableAdams.GammaSpaceHomotopyTheory.PtTop.{0}} (g : A ⟶ B) :
    StableAdams.GammaSpaceHomotopyTheory.PtSSet.toSSet.map (StableAdams.GammaSpaceHomotopyTheory.PtTop.singMap g) ≫ (singSSetIso B).hom =
      (singSSetIso A).hom ≫ TopCat.toSSet.map (TopCat.ofHom g.f) := rfl

/-- **Naturality of `derivedSphereHGEquiv`.** -/
theorem derivedSphereHGEquiv_natural (n m : ℕ) {Z Z' : SymmetricSpectrum} (hZ : IsLevelKan Z)
    (hZ' : IsLevelKan Z') (g : Z ⟶ Z')
    (x : SSet.π₀ ((MapG.obj (Opposite.op ((freeSpectrum n).obj (sphK m (𝟙_ PointedSSet.{0}))))).obj Z).right) :
    derivedSphereHGEquiv n m hZ' (SSet.mapπ₀
      ((MapG.obj (Opposite.op ((freeSpectrum n).obj (sphK m (𝟙_ PointedSSet.{0}))))).map g).right x) =
      hgMap (StableAdams.GammaSpaceHomotopyTheory.OmegaSpectrumReplacement.rmap ((forgetSeq.map g).f n)).f
        (StableAdams.GammaSpaceHomotopyTheory.OmegaSpectrumReplacement.rmap ((forgetSeq.map g).f n)).map_pt (derivedSphereHGEquiv n m hZ x) := by
  change zerothIterLoopEquiv m _ (StableAdams.GammaSpaceHomotopyTheory.singularPiZeroEquiv _ (SSet.mapπ₀ (singSSetIso _).hom
    (derivedSphereSingEquiv n m hZ' _))) = _
  rw [derivedSphereSingEquiv_natural n m hZ hZ' g x, mapπ₀_square (singSSetIso_natural _),
    StableAdams.GammaSpaceHomotopyTheory.singularPiZeroEquiv_naturality]
  exact zerothIterLoopEquiv_natural m _ _

end

end StableAdams.ConnectiveComplexKTheory.SymStab
