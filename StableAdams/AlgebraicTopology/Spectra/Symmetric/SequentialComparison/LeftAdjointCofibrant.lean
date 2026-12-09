module

public import StableAdams.AlgebraicTopology.Spectra.Sequential.StableHomotopyGroup.Product.Finite
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.SequentialComparison.LevelQuillenAdjunction
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.SequentialComparison.StableFibrationCofibration
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# `V` of a cofibrant sequential spectrum is projectively cofibrant

* **`V_cof_initial`**: if `initial.to X` has the left lifting property against sequential level trivial
  fibrations, then `initial.to (V X)` is a projective cofibration (`V_stableCof`, and `V`, a left
  adjoint, preserves the initial object). This is the source-cofibrancy input for the mapping-space
  criterion `WOmega_iff_of_cof` applied to `V f`.
-/

open CategoryTheory Limits MorphismProperty

namespace StableAdams.ConnectiveComplexKTheory.SymStab

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymSp StableAdams.SectionedFibrationClassification.SymSp.ProjLevel
open StableAdams.SectionedFibrationClassification.SymStab

noncomputable section

attribute [-instance] CategoryTheory.catToReflQuiver

/-- **`V` of a cofibrant sequential spectrum is projectively cofibrant.** -/
theorem V_cof_initial {X : StableAdams.GammaSpaceHomotopyTheory.Spectrum.{0}} (hX : seqLevelT.llp (initial.to X)) :
    genI.rlp.llp (initial.to (forgetSeqLeft.obj X)) := by
  have := forgetSeqAdj.leftAdjoint_preservesColimits
  have hI : IsInitial (forgetSeqLeft.obj (⊥_ StableAdams.GammaSpaceHomotopyTheory.Spectrum.{0})) :=
    initialIsInitial.isInitialObj forgetSeqLeft _
  have : IsIso (initial.to (forgetSeqLeft.obj (⊥_ StableAdams.GammaSpaceHomotopyTheory.Spectrum.{0}))) :=
    isIso_of_isInitial initialIsInitial hI _
  have e : initial.to (forgetSeqLeft.obj X) =
      initial.to (forgetSeqLeft.obj (⊥_ StableAdams.GammaSpaceHomotopyTheory.Spectrum.{0})) ≫ forgetSeqLeft.map (initial.to X) :=
    initial.hom_ext _ _
  rw [e]
  exact genI.rlp.llp.comp_mem _ _ (fun _ _ _ _ => inferInstance) (V_stableCof _ hX)

end

end StableAdams.ConnectiveComplexKTheory.SymStab
