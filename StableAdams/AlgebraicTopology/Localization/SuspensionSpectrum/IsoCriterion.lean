module

public import StableAdams.AlgebraicTopology.Localization.Spectra.SuspensionSpectrum
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# `sigmaP p` inverts `p`-local equivalences after `F₀ Sing`

For the actual derived suspension spectrum `sigmaP p = singFunctor ⋙ fzC ⋙ obPF p : PtCGWH ⥤ HP p`
and a based map `f : A ⟶ B` of CGWH spaces:

* **`sigmaP_map_isIso_of_WJp`**: if `F₀ Sing f` is a `p`-local equivalence (`WJp p`) then `(sigmaP p).map f` is an
  isomorphism (`HP p` is the localization of cofibrant spectra at `WCW (WJp p)`, `obPF_inverts`).
-/

open CategoryTheory Limits
open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.AlgebraicPermutativeCategories.KuSpectrumComparison StableAdams.PLocalPicardGroup.InvertibleSpectra
open StableAdams.ConnectiveComplexKTheory.SingularSmash StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.SymStab StableAdams.ConnectiveComplexKTheory.SymStab StableAdams.SectionedFibrationClassification.SymSp
open StableAdams.AlgebraicPermutativeCategories.CoefProduct StableAdams.SymmetricMonoidalLocalization.CentralMonoidal StableAdams.SmashingLocalization

noncomputable section

namespace StableAdams.PLocalPicardGroup.SuspHomology

variable (p : ℕ)

/-- **A `p`-local equivalence after `F₀ Sing` is inverted by `sigmaP p`.** -/
theorem sigmaP_map_isIso_of_WJp {A B : PtCGWH.{0}} (f : A ⟶ B)
    (hf : WJp p ((freeSpectrum 0).map (singFunctor.map f))) : IsIso ((sigmaP p).map f) := by
  have h : cofLocW p (fzC.map (singFunctor.map f)) := by
    change WJp p (fzC.map (singFunctor.map f)).hom
    rw [fzC_map_hom]
    exact hf
  exact obPF_inverts p _ h

end StableAdams.PLocalPicardGroup.SuspHomology
