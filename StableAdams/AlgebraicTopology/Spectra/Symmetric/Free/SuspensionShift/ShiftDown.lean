module

public import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.Monoidal.PushoutProductGenerators
import StableAdams.AlgebraicTopology.Spectra.Symmetric.Free.SuspensionShift.StableEquivalence
import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.Factorization
import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.Monoidal.StablePushoutProduct
import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableEquivalence.TwoOutOfThree
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# `λ_n ∧ F_aS⁰` is a stable equivalence

`lamWhisker_WOmega`: for all `n` and `a`, the map `λ_n ▷ F_aS⁰` is a stable equivalence. By the
square `lam_whisker` it is isomorphic, as an arrow, to `λ_{n+a}`.
-/

open CategoryTheory MonoidalCategory Limits MorphismProperty

namespace StableAdams.ConnectiveComplexKTheory.SymStab

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymSp StableAdams.SectionedFibrationClassification.SymSp.ProjLevel StableAdams.SectionedFibrationClassification.SymStab

/-- **`λ_n ∧ F_aS⁰` is a stable equivalence** (the square `lam_whisker`). -/
theorem lamWhisker_WOmega (n a : ℕ) : WOmega (lam n ▷ Wa a) :=
  WOmega.of_fac_left (lam_whisker n a (by omega)) (WOmega.of_iso _) (lam_WOmega (n + a))
    (WOmega.of_iso _)

end StableAdams.ConnectiveComplexKTheory.SymStab
