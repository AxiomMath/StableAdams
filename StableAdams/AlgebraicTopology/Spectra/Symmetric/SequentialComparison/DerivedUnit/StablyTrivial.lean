module

public import StableAdams.AlgebraicTopology.Spectra.Symmetric.SequentialComparison.DerivedUnit.SequentialColimit
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.Spectra.Sequential.StableHomotopyGroup.Product.ZeroSpectrum
import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableEquivalence.Cofiber.MapIntoOmegaSpectrum
import StableAdams.AlgebraicTopology.Spectra.Symmetric.SequentialComparison.KenBrown
import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableEquivalence.Cofiber.NaiveStableGroups
import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.Factorization
import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableEquivalence.TwoOutOfThree
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The derived unit at stably trivial cofibrant sequential spectra

**`derivedUnit_of_trivial`**: for a strictly cofibrant sequential spectrum `X` all of whose
sequential stable groups vanish, the derived unit of the actual adjunction `V ⊣ U` holds at `X`,
with the terminal symmetric spectrum as stable fibrant replacement (Ken Brown for `V`,
`V_map_WOmega_of_stable`, applied to `⊥ ⟶ X`; `U` of a terminal spectrum is zero). This is the
cone input of cofibre arguments for the derived unit.
-/

open CategoryTheory Limits

noncomputable section

namespace StableAdams.ConnectiveComplexKTheory.SymStab.DerivedUnitTrivial

open StableAdams.GammaSpaceHomotopyTheory (Spectrum PtSSet)
open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymSp StableAdams.SectionedFibrationClassification.SymSp.ProjLevel StableAdams.SectionedFibrationClassification.SymStab
open StableAdams.ConnectiveComplexKTheory.SymStab

/-- Maps between sequential spectra with vanishing stable groups are stable weak equivalences. -/
lemma stable_of_zero {X Y : Spectrum.{0}} (f : X ⟶ Y) (hX : ∀ q, IsZero (X.stableHomotopyGroup q))
    (hY : ∀ q, IsZero (Y.stableHomotopyGroup q)) : Spectrum.IsStableWeakEquivalence f := fun q =>
  ⟨⟨(hY q).to_ _, (hX q).eq_of_src _ _, (hY q).eq_of_src _ _⟩⟩

/-- `⊥` has vanishing sequential stable groups. -/
lemma initial_stable_zero (q : ℤ) : IsZero ((⊥_ Spectrum.{0}).stableHomotopyGroup q) := by
  have hz : IsZero (⊥_ Spectrum.{0}) :=
    Spectrum.isZero_zero.of_iso (initialIsInitial.uniqueUpToIso
      (Spectrum.isZero_zero.isInitial))
  exact StableAdams.GammaSpaceHomotopyTheory.StableHomotopyFiniteProducts.isZero_stableHomotopyGroup_of_isZero hz q

/-- **The derived unit at a stably trivial strictly cofibrant sequential spectrum.** -/
theorem derivedUnit_of_trivial {X : Spectrum.{0}} (hX : Spectrum.IsStrictCofibration (initial.to X))
    (h0 : ∀ q, IsZero (X.stableHomotopyGroup q)) : UnitAsm.DerivedUnit X := by
  have hb : Spectrum.IsStrictCofibration (initial.to (⊥_ Spectrum.{0})) := by
    rw [show initial.to (⊥_ Spectrum.{0}) = 𝟙 _ from initialIsInitial.hom_ext _ _]
    exact Spectrum.isStrictCofibration_id _
  have hf : Spectrum.IsStableWeakEquivalence (initial.to X) :=
    stable_of_zero _ initial_stable_zero h0
  have hV : WOmega (forgetSeqLeft.map (initial.to X)) := V_map_WOmega_of_stable _ hb hX hf
  have hVT : IsIso (forgetSeqLeft.map (initial.to X) ≫ terminal.from (forgetSeqLeft.obj X)) := by
    have hi : IsInitial (forgetSeqLeft.obj (⊥_ Spectrum.{0})) :=
      have := forgetSeqAdj.leftAdjoint_preservesColimits
      initialIsInitial.isInitialObj forgetSeqLeft _
    have hT : IsTerminal (forgetSeqLeft.obj (⊥_ Spectrum.{0})) :=
      IsTerminal.ofIso terminalIsTerminal
        (hi.uniqueUpToIso (CofRed.isInitial_of_isTerminal terminalIsTerminal)).symm
    exact isIso_of_isTerminal hT terminalIsTerminal _
  have hj : WOmega (terminal.from (forgetSeqLeft.obj X)) :=
    WOmega.of_precomp _ _ hV (WOmega.of_iso (asIso _))
  have hL : J.rlp (terminal.from (⊤_ SymmetricSpectrum)) := by
    have := isIso_of_isTerminal terminalIsTerminal terminalIsTerminal (terminal.from (⊤_ SymmetricSpectrum))
    exact MorphismProperty.rlp_of_isIso _ _
  have hUT : ∀ q, IsZero ((forgetSeq.obj (⊤_ SymmetricSpectrum)).stableHomotopyGroup q) := fun q =>
    StableAdams.GammaSpaceHomotopyTheory.StableHomotopyFiniteProducts.isZero_stableHomotopyGroup_of_isZero (isZero_forgetSeq_terminal terminalIsTerminal) q
  exact ⟨⊤_ SymmetricSpectrum, terminal.from _, hL, hj, stable_of_zero _ h0 hUT⟩

end StableAdams.ConnectiveComplexKTheory.SymStab.DerivedUnitTrivial
