module

public import StableAdams.AlgebraicTopology.Spectra.Symmetric.LoopShift.Tower.Iterate
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.LoopShift.SignLaw.SuspensionCube
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.Spectra.Symmetric.LoopShift.Twist.RealizedLoopShift
import StableAdams.AlgebraicTopology.Spectra.Symmetric.LoopShift.Tower.ColimitUnitLevelEquivalence
import StableAdams.AlgebraicTopology.Spectra.Symmetric.LoopShift.SignLaw.PreservedByLoopShift
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# `R^∞ E` is a level-Kan `Ω`-spectrum

* `realAdjoint_eq`: the realized adjoint structure map of `U Z` at `(x, t)` is the realized
  evaluation `rEv1` of `|adjStruct Z n| x` at `t` (`adjStruct = curry circStruct`, `rEv1_curry`,
  `rPsi_circ`);
* `omega_of_adjStruct_weak`: a level-Kan spectrum whose simplicial adjoint structure maps are weak
  equivalences is an `Ω`-spectrum (`rEv1P_weak`, `rb_eq`);
* **`RInf_omega`**, **`RInf_rlp_J`**: for the level-Kan `E` receiving a level weak `F_0 K ⟶ E`,
  `R^∞ E` is an `Ω`-spectrum and `J`-fibrant (`rMap_RInf_levelW`, `rMap_level`,
  `rlp_genJ_terminal_iff_omega`).
-/

open CategoryTheory MonoidalCategory MonoidalClosed Limits

noncomputable section

namespace StableAdams.ConnectiveComplexKTheory.SymStab.RInfFibrant

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymSp StableAdams.SectionedFibrationClassification.SymSp.ProjLevel StableAdams.SectionedFibrationClassification.SymStab
open StableAdams.ConnectiveComplexKTheory.SymStab StableAdams.GammaSpaceHomotopyTheory
open StableAdams.ConnectiveComplexKTheory.SymStab.RInfOmega StableAdams.ConnectiveComplexKTheory.SymStab.RealizedLoopShiftTwist

attribute [-instance] CategoryTheory.catToReflQuiver

/-- **The realized adjoint structure map is the realized evaluation of `adjStruct`.** -/
lemma realAdjoint_eq (Z : SymmetricSpectrum) (n : ℕ) (x : SSet.toTop.obj ((evSpectrum n).obj Z).right)
    (t : unitInterval) :
    SuspCube.rEv1 ((evSpectrum (n + 1)).obj Z) (SSet.toTop.map (adjStruct Z n).right x, t) =
      (forgetSeq.obj Z).realStruct n (x, t) :=
  (SignR.rEv1_curry (circStruct Z n) x t).trans (SuspCube.rPsi_circ Z n (x, t))

/-- **Level-Kan spectra with weak simplicial adjoint structure maps are `Ω`-spectra.** -/
theorem omega_of_adjStruct_weak (Z : SymmetricSpectrum) (hK : IsLevelKan Z)
    (h : ∀ n, SSetW.IsWeakEquivalence (adjStruct Z n).right) : IsOmegaSpectrum Z := by
  intro n
  have : SSet.KanComplex ((evSpectrum (n + 1)).obj Z).right := kanComplex_of_isLevelKan hK (n + 1)
  have hc : IsWeakHomotopyEquivalence
      ((rEv1P ((evSpectrum (n + 1)).obj Z)).comp (SSet.toTop.map (adjStruct Z n).right).hom) :=
    (rEv1P_weak _).comp (h n)
  exact weak_transport (TwistSign.rb_eq Z (n + 1)).symm _ ((forgetSeq.obj Z).realAdjoint n)
    (fun x t => realAdjoint_eq Z n x t) hc

variable (E : SymmetricSpectrum) (K : PointedSSet.{0})
  (f : (StableAdams.SectionedFibrationClassification.SymSp.freeSpectrum 0).obj K ⟶ E) (hf : levelW f) (hE : IsLevelKan E)

include hf hE in
/-- **`R^∞ E` is an `Ω`-spectrum.** -/
theorem RInf_omega : IsOmegaSpectrum (RInf E) := by
  refine omega_of_adjStruct_weak (RInf E) (RInf_isLevelKan hE) fun n => ?_
  have e := congrArg Under.Hom.right (rMap_level n (RInf E))
  rw [Under.comp_right] at e
  rw [← e]
  exact (rMap_RInf_levelW E K f hf hE n).comp (right_weak (Lc n (RInf E)))

include hf hE in
/-- **`R^∞ E` is `J`-fibrant.** -/
theorem RInf_rlp_J : J.rlp (terminal.from (RInf E)) :=
  (rlp_genJ_terminal_iff_omega _).2 ⟨RInf_isLevelKan hE, RInf_omega E K f hf hE⟩

end StableAdams.ConnectiveComplexKTheory.SymStab.RInfFibrant
