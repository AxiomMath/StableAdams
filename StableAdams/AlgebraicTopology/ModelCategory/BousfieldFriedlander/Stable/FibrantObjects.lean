module

public import StableAdams.AlgebraicTopology.ModelCategory.BousfieldFriedlander.Stable.LocalizationAxioms
public import StableAdams.AlgebraicTopology.ModelCategory.BousfieldFriedlander.Localization.PullbackResolution
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.Spectra.Sequential.OmegaSpectrum.Replacement.PreservesFiniteLimits
import StableAdams.Topology.Homotopy.HomotopyGroup.LoopMapWeakEquivalence
import StableAdams.AlgebraicTopology.ModelCategory.BousfieldFriedlander.Localization.ModelStructure
import StableAdams.AlgebraicTopology.Spectra.Sequential.OmegaSpectrum.Replacement.IsOmegaSpectrum
import StableAdams.AlgebraicTopology.Spectra.Sequential.OmegaSpectrum.Replacement.DetectsStableEquivalence
import StableAdams.AlgebraicTopology.ModelCategory.BousfieldFriedlander.Localization.UnitSquareLocalTarget
import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.TwoOutOfThree
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Fibrant objects of the stable model are the levelwise Kan `Ω`-spectra

Remaining clause of `sequential-spectra-stable-model`.

* `isOmegaSpectrum_of_isLevelWeak`: if `f : E ⟶ F` is a level weak equivalence and `F` is an
  `Ω`-spectrum, then `E` is an `Ω`-spectrum (naturality of the realized adjoint
  `Spectrum.realAdjoint` in spectrum maps, `Ω` of a based map bijective on positive homotopy
  groups is weak, two-out-of-three);
* `isLevelWeak_qUnit_iff_isOmegaSpectrum`: `η_E` is level weak iff `E` is an `Ω`-spectrum;
* `isLevelFibration_toZero_iff`: `E ⟶ 0` is a level fibration iff every `Eₙ` is Kan;
* `fibQ_toZero_iff`: `E ⟶ 0` is a `Q`-fibration iff `E` is a levelwise Kan `Ω`-spectrum (the
  unit square of `E ⟶ 0` is homotopy cartesian iff `η_E` is level weak, as `Q 0` is terminal,
  so `η_0` is an isomorphism; `SequentialStableModelStructure.isHomotopyCartesian_unit_square_iff`).
-/

open CategoryTheory Limits MorphismProperty HomotopicalAlgebra

universe u

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.SequentialStableModelStructure

open Spectrum PtSSet RealizationPiZero StableAdams.GammaSpaceHomotopyTheory.PuncturedCellRetraction StableAdams.GammaSpaceHomotopyTheory.PuncturedCellRetraction.LoopSpaceHomotopyGroupShift StableAdams.GammaSpaceHomotopyTheory.StablePushoutMayerVietoris

variable {E F : Spectrum.{u}}

/-- **Level weak maps reflect the `Ω`-condition**: if `f : E ⟶ F` is a level weak equivalence and
`F` is an `Ω`-spectrum then so is `E`. -/
theorem isOmegaSpectrum_of_isLevelWeak (f : E ⟶ F) (hf : IsLevelWeakEquivalence f)
    (hF : F.IsOmegaSpectrum) : E.IsOmegaSpectrum := by
  intro n
  have hw : ∀ m, IsWeakHomotopyEquivalence (realMap f m).f := fun m => hf m
  have hloop := RelativeCategoryHammocks.LoopWeak.isWeakHomotopyEquivalence_pathPost (realMap f (n + 1)).f
    (realMap f (n + 1)).map_pt (fun k => (hw (n + 1)).2 k _)
  have hsq : (F.realAdjoint n).comp (realMap f n).f =
      (pathPost (realMap f (n + 1)).f (realMap f (n + 1)).map_pt).comp (E.realAdjoint n) := by
    ext e t
    exact realStruct_naturality f n e t
  have hcomp : IsWeakHomotopyEquivalence ((F.realAdjoint n).comp (realMap f n).f) :=
    (hF n).comp (hw n)
  rw [hsq] at hcomp
  exact (IsWeakHomotopyEquivalence.comp_iff_left hloop).1 hcomp

/-- **`η_E` is level weak iff `E` is an `Ω`-spectrum.** -/
theorem isLevelWeak_qUnit_iff_isOmegaSpectrum (E : Spectrum.{u}) :
    IsLevelWeakEquivalence (qUnitNat.app E) ↔ E.IsOmegaSpectrum :=
  ⟨fun h => isOmegaSpectrum_of_isLevelWeak _ h (OmegaSpectrumReplacement.explicit_omega_colimit_fibrancy E).2,
    TwoSidedGrothendieckInvariance.isLevelWeak_qUnit_of_isOmegaSpectrum⟩

open SSet.modelCategoryQuillen in
lemma kanComplex_iff_rlp (X : SSet.{u}) : SSet.KanComplex X ↔ J.rlp (terminal.from X) := by
  rw [SSet.KanComplex, isFibrant_iff, fibration_iff]

/-- The underlying simplicial sets of the levels of the zero spectrum are terminal. -/
def isTerminal_toSSet_zero (n : ℕ) : IsTerminal (toSSet.obj (Spectrum.zero.{u}.E n)) :=
  isTerminalOfUnique _ fun _ => (inferInstance : Unique PUnit.{u + 1})

open SSet.modelCategoryQuillen in
/-- **`E ⟶ 0` is a level fibration iff every `Eₙ` is Kan.** -/
theorem isLevelFibration_toZero_iff (E : Spectrum.{u}) :
    IsLevelFibration (toZero E) ↔ ∀ n, SSet.KanComplex (toSSet.obj (E.E n)) := by
  refine forall_congr' fun n => ?_
  rw [kanComplex_iff_rlp]
  let e : toSSet.obj (Spectrum.zero.{u}.E n) ≅ ⊤_ SSet.{u} :=
    (isTerminal_toSSet_zero n).uniqueUpToIso terminalIsTerminal
  have h : terminal.from (toSSet.obj (E.E n)) = toSSet.map ((toZero E).f n) ≫ e.hom :=
    terminal.hom_ext _ _
  rw [h]
  exact (MorphismProperty.cancel_right_of_respectsIso J.rlp _ e.hom).symm

attribute [local instance] StrictSequentialSpectrumModel.StrictModel.strictModel

/-- The unit of the zero spectrum is an isomorphism (`Q 0` is terminal). -/
lemma isIso_qUnit_zero : IsIso (qUnitNat.{u}.app Spectrum.zero) :=
  isIso_of_isTerminal isTerminalZero isTerminal_qZero _

lemma isLevelWeak_qUnit_zero : IsLevelWeakEquivalence (qUnitNat.{u}.app Spectrum.zero) := by
  have := isIso_qUnit_zero.{u}
  have : WeakEquivalence (qUnitNat.{u}.app Spectrum.zero) := inferInstance
  exact (weakEquivalence_iff _).1 this

/-- **The unit square of `E ⟶ 0` is homotopy cartesian iff `η_E` is level weak.** -/
theorem isHomotopyCartesian_unit_toZero_iff (E : Spectrum.{u}) :
    stableData.IsHomotopyCartesian (stableData.η.app Spectrum.zero) (stableData.Q.map (toZero E))
        (toZero E) (stableData.η.app E) (DegreewiseHammockComparison.unit_square stableData (toZero E)) ↔
      IsLevelWeakEquivalence (qUnitNat.app E) := by
  rw [isHomotopyCartesian_unit_square_iff stableData (toZero E)
    ((weakEquivalence_iff _).2 isLevelWeak_qUnit_zero), weakEquivalence_iff]
  rfl

/-- **`E ⟶ 0` is a `Q`-fibration iff `E` is a levelwise Kan `Ω`-spectrum.** -/
theorem fibQ_toZero_iff (E : Spectrum.{u}) :
    stableData.FibQ (toZero E) ↔ E.IsKanOmegaSpectrum := by
  rw [TwoSidedNerveBarComparison.QLocalModel.fibQ_iff stableData_A4 stableData_A5 stableData_A6,
    isHomotopyCartesian_unit_toZero_iff, isLevelWeak_qUnit_iff_isOmegaSpectrum,
    IsKanOmegaSpectrum, and_comm]
  exact and_congr_right' (isLevelFibration_toZero_iff E)

end StableAdams.GammaSpaceHomotopyTheory.SequentialStableModelStructure
