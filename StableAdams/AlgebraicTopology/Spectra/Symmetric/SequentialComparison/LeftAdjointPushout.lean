module

public import StableAdams.AlgebraicTopology.Spectra.Symmetric.SequentialComparison.LeftAdjoint
import Mathlib.Combinatorics.Quiver.ReflQuiver
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# `V` preserves pushout squares

**`V_isPushout`**: the left adjoint `V = forgetSeqLeft` of `forgetSeqAdj : V ⊣ U` carries pushout
squares of sequential spectra to pushout squares of symmetric spectra.
-/

open CategoryTheory Limits

noncomputable section

namespace StableAdams.ConnectiveComplexKTheory.SymStab.SequentialToSymmetricPushouts

open StableAdams.GammaSpaceHomotopyTheory (Spectrum PtSSet)
open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymSp StableAdams.ConnectiveComplexKTheory.SymStab

attribute [-instance] CategoryTheory.catToReflQuiver

/-- `V` preserves pushout squares. -/
theorem V_isPushout {W X Y Z : Spectrum.{0}} {a : W ⟶ X} {b : W ⟶ Y} {u : X ⟶ Z} {v : Y ⟶ Z}
    (h : IsPushout a b u v) :
    IsPushout (forgetSeqLeft.map a) (forgetSeqLeft.map b) (forgetSeqLeft.map u) (forgetSeqLeft.map v) :=
  have := forgetSeqAdj.leftAdjoint_preservesColimits
  h.map forgetSeqLeft

end StableAdams.ConnectiveComplexKTheory.SymStab.SequentialToSymmetricPushouts
