module

public import StableAdams.AlgebraicTopology.Spectra.Sequential.OmegaSpectrum.Replacement.Functor
public import StableAdams.AlgebraicTopology.Spectra.Sequential.StableHomotopyGroup.Basic
public import StableAdams.AlgebraicTopology.Spectra.Sequential.SimplicialEnrichment
public import StableAdams.AlgebraicTopology.ModelCategory.BousfieldFriedlander.Strict.ModelStructure
public import StableAdams.AlgebraicTopology.ModelCategory.BousfieldFriedlander.Localization.Basic
import StableAdams.AlgebraicTopology.Spectra.Sequential.OmegaSpectrum.Replacement.DetectsStableEquivalence
import StableAdams.AlgebraicTopology.Spectra.Sequential.StableHomotopyGroup.LevelFibrationPullback
import StableAdams.AlgebraicTopology.ModelCategory.BousfieldFriedlander.Stable.PushoutProduct
import StableAdams.AlgebraicTopology.Spectra.Sequential.MayerVietoris.Exactness
import StableAdams.AlgebraicTopology.ModelCategory.BousfieldFriedlander.Localization.FirstAxioms
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The `Q`-local data for the stable model structure on sequential spectra

The `Q`-local data `stableData` on the
strict model (`StrictSequentialSpectrumModel.StrictModel.strictModel`, functorial factorizations `strictFact₁`,
`strictFact₂`) with the actual `Q = Spectrum.qFunctor` and unit `η = Spectrum.qUnitNat`:

* `W_Q` is exactly the all-integer stable weak class (`wQ_iff`, `Q`-detection);
* (A4), (A5) hold; (A6) holds: its pullback half by stable pullback invariance
  along level fibrations (every `Fib_Q` map is a level fibration, `fibQ_le_fibrations`), its
  pushout half by stable excision for level-monomorphic pushouts
  (`sequentialStableMonoPushoutExcision`, strict cofibrations being level monos);
* hence the Bousfield–Friedlander `Q`-localization theorem applies and gives a proper model
  structure with cofibrations the strict cofibrations, weak equivalences the stable weak
  equivalences and fibrations `Fib_Q` (`SequentialStableModelStructure.stableModelCategory`);
* it satisfies the simplicial model axiom with the specified enrichment `mapSSet` and tensor
  (`stableModel_SM7`, from the stable pushout-product axiom).

The statement that fibrant objects are levelwise Kan `Ω`-spectra is not proved in this file.
-/

open CategoryTheory Limits MorphismProperty HomotopicalAlgebra

universe u

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.StablePushoutMayerVietoris

open PtSSet Spectrum PuncturedCellRetraction SignedWordHammockDiagram.StrictSimplicial

attribute [local instance] StrictSequentialSpectrumModel.StrictModel.strictModel

instance strictLeftProper : ProperModelDerivedPullback.IsLeftProper Spectrum.{u} := StrictSequentialSpectrumModel.StrictModel.isLeftProper
instance strictRightProper : ProperModelDerivedPullback.IsRightProper Spectrum.{u} := StrictSequentialSpectrumModel.StrictModel.isRightProper

/-- The `Q`-local data on the strict model, with the actual `Q` and `η`. -/
def stableData : QLocalData Spectrum.{u} where
  factCof := StrictSequentialSpectrumModel.StrictModel.strictFact₁
  factTrivCof := StrictSequentialSpectrumModel.StrictModel.strictFact₂
  Q := qFunctor
  η := qUnitNat

theorem wQ_iff {E F : Spectrum.{u}} (f : E ⟶ F) :
    stableData.WQ f ↔ IsStableWeakEquivalence f :=
  (TwoSidedGrothendieckInvariance.isStableWeak_iff_isLevelWeak_qMap f).symm

theorem stableData_A4 : stableData.{u}.A4 := fun _ _ _ hf =>
  TwoSidedGrothendieckInvariance.isLevelWeak_qMap_of_isLevelWeak hf

theorem stableData_A5 : stableData.{u}.A5 := fun E =>
  ⟨TwoSidedGrothendieckInvariance.isLevelWeak_qMap_qUnit E, TwoSidedGrothendieckInvariance.isLevelWeak_qUnit_qObj E⟩

theorem fibQ_le_fibrations {X Y : Spectrum.{u}} (g : X ⟶ Y) (hg : stableData.FibQ g) :
    IsLevelFibration g := by
  have : fibrations Spectrum.{u} g := by
    rw [← rlp_eq_of_wfs (trivialCofibrations Spectrum.{u}) (fibrations Spectrum.{u})]
    intro A B i hi
    obtain ⟨hi1, hi2⟩ := (mem_trivialCofibrations_iff i).1 hi
    exact hg i ⟨(HomotopicalAlgebra.cofibration_iff i).1 hi1,
      stableData_A4 i ((HomotopicalAlgebra.weakEquivalence_iff i).1 hi2)⟩
  exact this

theorem stableData_A6 : stableData.{u}.A6 := by
  refine ⟨fun P X Y B fst snd f g h hf hg => ?_, fun A B X P t l r b h ht hl => ?_⟩
  · rw [wQ_iff] at hf ⊢
    exact SimplicialIndexBarEvaluation.stable_pullback_invariance_along_level_fibrations h hf (fibQ_le_fibrations g hg)
  · rw [wQ_iff] at ht ⊢
    have hl' : IsStrictCofibration l := hl
    have : ∀ n, Mono (toSSet.map (l.f n)) := fun n =>
      (DegreewiseHammockComparison.StrictDet.mono_toSSet_iff _).2 (IsStrictCofibration.mono_f hl' n)
    exact sequentialStableMonoPushoutExcision l t r b h ht

/-- **The simplicial model axiom for the stable model**, with the specified enrichment and
tensor: for a strict cofibration `i` and a `Fib_Q`-map `p`, the mapping-complex arrow is a Kan
fibration, trivial if `i` or `p` is stable weak. -/
theorem stableModel_SM7 {E F X Y : Spectrum.{u}} (i : E ⟶ F) (hi : IsStrictCofibration i)
    (p : X ⟶ Y) (hp : stableData.FibQ p) (sq : mapSSetBifunctor.PullbackObjObj i p) :
    SimplicialModelFunctionComplex.IsKanFibration sq.π ∧
      (IsStableWeakEquivalence i ∨ IsStableWeakEquivalence p → SSetW.IsWeakEquivalence sq.π) :=
  stableMappingArrow (fun p => stableData.FibQ p)
    (fun i p hi hw hp => hp i ⟨hi, (wQ_iff i).2 hw⟩)
    (fun i p hi hp hw => by
      have hT : trivialFibrations Spectrum.{u} p := by
        rw [← PointedSimplicialSetModel.QLocalData.fibQ_inf_wQ_eq stableData stableData_A4]
        exact ⟨hp, (wQ_iff p).2 hw⟩
      exact StrictSequentialSpectrumModel.StrictModel.lift_cof_trivFib i p hi hT)
    i hi p hp sq

end StableAdams.GammaSpaceHomotopyTheory.StablePushoutMayerVietoris
