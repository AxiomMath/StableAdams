module

public import StableAdams.AlgebraicTopology.GammaSpace.SegalSpectrum.LevelOneBar
public import StableAdams.AlgebraicTopology.Spectra.Sequential.StableHomotopyGroup.Basic
import Mathlib.CategoryTheory.Limits.FunctorCategory.Finite
import StableAdams.AlgebraicTopology.Spectra.Sequential.OmegaSpectrum.Replacement.PreservesPullback
import StableAdams.AlgebraicTopology.Spectra.Sequential.Limits
import StableAdams.AlgebraicTopology.Spectra.Sequential.OmegaSpectrum.Replacement.PreservesLevelFibration
import StableAdams.AlgebraicTopology.Spectra.Sequential.OmegaSpectrum.Replacement.DetectsStableEquivalence
import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.Properness
import StableAdams.AlgebraicTopology.SimplicialSet.Pointed.ModelCategory
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Stable pullback invariance along level fibrations

In a strict pullback square of
sequential spectra
```
P --pa--> A
|pb       |f
v         v
B --g---> C
```
if `f` is stable weak and `g` is a level Kan fibration, then `pb` is stable weak. No hypothesis on
the base, the connectivity of the levels or the stable degrees (`IsStableWeakEquivalence` is
quantified over all `q : ℤ`).

Proof: the actual `Q` preserves the pullback square
(`Spectrum.isPullback_qMapHom`), `Q f` is level weak (`TwoSidedGrothendieckInvariance.isStableWeak_iff_isLevelWeak_qMap`),
`Q g` is a level Kan fibration (`OmegaSpectrumReplacement.isLevelFibration_qMapHom`); at every level the square of
underlying simplicial sets is a pullback (`Spectrum.level` and `PtSSet.toSSet` preserve
pullbacks), so simplicial right properness (`PuncturedCellRetraction.isWeakEquivalence_of_isPullback_fibration`)
makes `(Q pb)_n` weak; the reverse direction of Q-detection concludes.
-/

open CategoryTheory Limits HomotopicalAlgebra

universe u

namespace StableAdams.GammaSpaceHomotopyTheory.SimplicialIndexBarEvaluation

open Spectrum SSet.modelCategoryQuillen

/-- **Stable pullback invariance along level fibrations.** -/
theorem stable_pullback_invariance_along_level_fibrations {P A B C : Spectrum.{u}}
    {pa : P ⟶ A} {pb : P ⟶ B} {f : A ⟶ C} {g : B ⟶ C} (sq : IsPullback pa pb f g)
    (hf : IsStableWeakEquivalence f) (hg : IsLevelFibration g) : IsStableWeakEquivalence pb := by
  rw [TwoSidedGrothendieckInvariance.isStableWeak_iff_isLevelWeak_qMap] at hf ⊢
  have hQ := isPullback_qMapHom sq
  have hgQ := OmegaSpectrumReplacement.isLevelFibration_qMapHom g hg
  intro n
  have hn : IsPullback (PtSSet.toSSet.map ((level n).map (qMapHom pa)))
      (PtSSet.toSSet.map ((level n).map (qMapHom pb)))
      (PtSSet.toSSet.map ((level n).map (qMapHom f)))
      (PtSSet.toSSet.map ((level n).map (qMapHom g))) :=
    (hQ.map (level n)).map PtSSet.toSSet
  have : Fibration (PtSSet.toSSet.map ((level n).map (qMapHom g))) :=
    (SSet.modelCategoryQuillen.fibration_iff _).2 (hgQ n)
  exact @PuncturedCellRetraction.isWeakEquivalence_of_isPullback_fibration _ _ _ _ _ _ _ _ hn (hf n) this

end StableAdams.GammaSpaceHomotopyTheory.SimplicialIndexBarEvaluation
