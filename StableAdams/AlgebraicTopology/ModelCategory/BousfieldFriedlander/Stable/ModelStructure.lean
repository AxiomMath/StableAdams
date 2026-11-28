module

public import StableAdams.AlgebraicTopology.ModelCategory.BousfieldFriedlander.Localization.ModelStructure
public import StableAdams.AlgebraicTopology.ModelCategory.BousfieldFriedlander.Stable.LocalizationAxioms
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.HaveILetI
import StableAdams.AlgebraicTopology.Spectra.Sequential.StableHomotopyGroup.StableWeakEquivalence
import StableAdams.AlgebraicTopology.ModelCategory.BousfieldFriedlander.Stable.FibrantObjects
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The Bousfield–Friedlander stable model structure on sequential spectra

The Bousfield–Friedlander stable model structure on sequential spectra of pointed simplicial sets
(structure maps `S¹ ∧ Eₙ → Eₙ₊₁`, `Spectrum`), as the `Q`-localization
`stableModelCategory` of the strict model with the actual `Q = Spectrum.qFunctor`:

* cofibrations: the strict cofibrations;
* weak equivalences: the stable weak equivalences, i.e. the maps inducing isomorphisms on every
  sequential stable homotopy group `π_q`, `q ∈ ℤ` (`IsStableWeakEquivalence` unfolded); every
  level weak equivalence is one;
* fibrations: `Fib_Q`, the level fibrations with homotopy cartesian unit square;
* left and right proper; simplicial model axiom (SM7) for the specified enrichment `mapSSet`;
* **fibrant objects are exactly the levelwise Kan `Ω`-spectra** (`isFibrant_stable_iff`).
-/

open CategoryTheory Limits MorphismProperty HomotopicalAlgebra

universe u

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.SequentialStableModelStructure

open Spectrum PtSSet StableAdams.GammaSpaceHomotopyTheory.PuncturedCellRetraction StableAdams.GammaSpaceHomotopyTheory.StablePushoutMayerVietoris

attribute [local instance] StrictSequentialSpectrumModel.StrictModel.strictModel

/-- The stable model category on (a type synonym of) sequential spectra. -/
@[instance_reducible]
def stableModelCategory : ModelCategory (TwoSidedNerveBarComparison.QLocalModel.QLoc stableData.{u}) :=
  TwoSidedNerveBarComparison.QLocalModel.modelCategory stableData_A4 stableData_A5 stableData_A6

/-- The fibrations of `stableModelCategory` are `Fib_Q`. -/
lemma stable_fibrations_eq :
    (@fibrations _ _ stableModelCategory.{u}.categoryWithFibrations :
      MorphismProperty Spectrum.{u}) = stableData.FibQ := rfl

/-- **Fibrant objects of the stable model are exactly the levelwise Kan `Ω`-spectra.** -/
theorem isFibrant_stable_iff (E : TwoSidedNerveBarComparison.QLocalModel.QLoc stableData.{u}) :
    @IsFibrant (TwoSidedNerveBarComparison.QLocalModel.QLoc stableData.{u}) _
        stableModelCategory.{u}.categoryWithFibrations _ E ↔
      Spectrum.IsKanOmegaSpectrum (E : Spectrum.{u}) := by
  letI := stableModelCategory.{u}
  refine (HomotopicalAlgebra.isFibrant_iff E).trans ((fibration_iff _).trans ?_)
  let e : Spectrum.zero.{u} ≅ ⊤_ (TwoSidedNerveBarComparison.QLocalModel.QLoc stableData.{u}) :=
    isTerminalZero.uniqueUpToIso terminalIsTerminal
  have h : terminal.from (C := TwoSidedNerveBarComparison.QLocalModel.QLoc stableData.{u}) E =
      (toZero (E : Spectrum.{u}) ≫ e.hom : (E : Spectrum.{u}) ⟶ _) :=
    terminal.hom_ext _ _
  haveI : IsIso (C := Spectrum.{u}) e.hom := ⟨⟨e.inv, e.hom_inv_id, e.inv_hom_id⟩⟩
  have key : stableData.FibQ (toZero (E : Spectrum.{u}) ≫ e.hom) ↔
      stableData.FibQ (toZero (E : Spectrum.{u})) :=
    MorphismProperty.cancel_right_of_respectsIso
      ((cofibrations Spectrum.{u} ⊓ stableData.WQ).rlp) (toZero (E : Spectrum.{u})) e.hom
  exact (Iff.of_eq (congrArg (fun g => stableData.FibQ g) h)).trans
    (key.trans (fibQ_toZero_iff _))

/-- All clauses of the stable model structure for the explicit witness
`stableModelCategory`. -/
theorem stableModelCategory_clauses :
      (∀ {E F : Spectrum.{u}} (f : E ⟶ F),
        (@cofibrations _ _ stableModelCategory.{u}.categoryWithCofibrations : MorphismProperty Spectrum.{u}) f ↔
          IsStrictCofibration f) ∧
      (∀ {E F : Spectrum.{u}} (f : E ⟶ F),
        (@weakEquivalences _ _ stableModelCategory.{u}.categoryWithWeakEquivalences : MorphismProperty Spectrum.{u}) f ↔
          ∀ q : ℤ, IsIso (stableHomotopyGroupMap f q)) ∧
      (∀ {E F : Spectrum.{u}} (f : E ⟶ F), IsLevelWeakEquivalence f →
        (@weakEquivalences _ _ stableModelCategory.{u}.categoryWithWeakEquivalences : MorphismProperty Spectrum.{u}) f) ∧
      (@fibrations _ _ stableModelCategory.{u}.categoryWithFibrations : MorphismProperty Spectrum.{u}) =
        stableData.FibQ ∧
      (∀ {X Y : Spectrum.{u}} (f : X ⟶ Y), stableData.FibQ f ↔ fibrations Spectrum.{u} f ∧
        stableData.IsHomotopyCartesian (stableData.η.app Y) (stableData.Q.map f) f
          (stableData.η.app X) (DegreewiseHammockComparison.unit_square stableData f)) ∧
      @ProperModelDerivedPullback.IsLeftProper (TwoSidedNerveBarComparison.QLocalModel.QLoc stableData.{u}) _ stableModelCategory.{u} ∧
      @ProperModelDerivedPullback.IsRightProper (TwoSidedNerveBarComparison.QLocalModel.QLoc stableData.{u}) _ stableModelCategory.{u} ∧
      (∀ {E F X Y : Spectrum.{u}} (i : E ⟶ F), IsStrictCofibration i →
        ∀ (p : X ⟶ Y), (@fibrations _ _ stableModelCategory.{u}.categoryWithFibrations : MorphismProperty Spectrum.{u}) p →
          ∀ (sq : mapSSetBifunctor.PullbackObjObj i p),
            SimplicialModelFunctionComplex.IsKanFibration sq.π ∧
              (IsStableWeakEquivalence i ∨ IsStableWeakEquivalence p →
                SSetW.IsWeakEquivalence sq.π)) ∧
      ∀ E : TwoSidedNerveBarComparison.QLocalModel.QLoc stableData.{u},
        @IsFibrant (TwoSidedNerveBarComparison.QLocalModel.QLoc stableData.{u}) _ stableModelCategory.{u}.categoryWithFibrations _ E ↔
          Spectrum.IsKanOmegaSpectrum (E : Spectrum.{u}) :=
  ⟨fun f => Iff.rfl, fun f => (wQ_iff f), fun f hf =>
    (wQ_iff f).2 (RelativeCategoryHammocks.levelWeak_le_stableWeak hf), rfl,
    fun f => TwoSidedNerveBarComparison.QLocalModel.fibQ_iff stableData_A4 stableData_A5 stableData_A6 f,
    TwoSidedNerveBarComparison.QLocalModel.isLeftProper _ _ _, TwoSidedNerveBarComparison.QLocalModel.isRightProper _ _ _,
    fun i hi p hp sq => stableModel_SM7 i hi p hp sq, isFibrant_stable_iff⟩

end StableAdams.GammaSpaceHomotopyTheory.SequentialStableModelStructure
