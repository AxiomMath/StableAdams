module

public import StableAdams.AlgebraicTopology.ModelCategory.BousfieldFriedlander.Stable.ModelStructure
public import StableAdams.AlgebraicTopology.ModelCategory.BousfieldFriedlander.Localization.FunctorialFactorization
public import StableAdams.AlgebraicTopology.ModelCategory.BousfieldFriedlander.Strict.Simplicial
import Mathlib.CategoryTheory.LiftingProperties.ParametrizedAdjunction
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.Spectra.Sequential.StableHomotopyGroup.StableWeakEquivalence
import StableAdams.AlgebraicTopology.ModelCategory.BousfieldFriedlander.Stable.PushoutProduct
import StableAdams.AlgebraicTopology.ModelCategory.BousfieldFriedlander.Localization.FirstAxioms
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The stable model of sequential spectra as a simplicial model category

`stableSimplicialModelData`: the stable model `stableModelCategory` on sequential spectra, with
the specified enrichment `Spectrum.mapSSet` (`SignedWordHammockDiagram.StrictSimplicial.spectrumSimplicial`), the
specified tensor and cotensor with their adjunction bijections, associativity and unit
comparisons (those of the strict `OperadicCoendMonad.StrictSimplicial.simplicialModelData`), functorial
factorizations for the stable classes (`SequentialStableModelStructure.qLocFactCof`, `SequentialStableModelStructure.qLocFactTrivCof`) and SM7
for the stable classes (`stableMappingArrow'`), packaged in the project's simplicial model
convention `SimplicialModelFunctionComplex.SimplicialModelData` (`simplicial-model-function-complex-data`).
-/

open CategoryTheory Limits MorphismProperty HomotopicalAlgebra Opposite MonoidalCategory
  SimplicialCategory

universe u

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.SequentialStableModelStructure

open PtSSet Spectrum SignedWordHammockDiagram.StrictSimplicial StableAdams.GammaSpaceHomotopyTheory.StablePushoutMayerVietoris

attribute [local instance] KanQuillen.modelCategory

/-- **SM7 for the stable classes**, for any bifunctor `G` with a parametrized adjunction
`tensorBif ⊣₂ G` (the proof of `StablePushoutMayerVietoris.stableMappingArrow`). -/
theorem stableMappingArrow' {G : Spectrum.{u}ᵒᵖ ⥤ Spectrum.{u} ⥤ SSet.{u}}
    (adj : tensorBif.{u} ⊣₂ G) (Fib : ∀ {X Y : Spectrum.{u}}, (X ⟶ Y) → Prop)
    (hTC : ∀ {E F X Y : Spectrum.{u}} (i : E ⟶ F) (p : X ⟶ Y), IsStrictCofibration i →
      IsStableWeakEquivalence i → Fib p → HasLiftingProperty i p)
    (hC : ∀ {E F X Y : Spectrum.{u}} (i : E ⟶ F) (p : X ⟶ Y), IsStrictCofibration i →
      Fib p → IsStableWeakEquivalence p → HasLiftingProperty i p)
    {E F X Y : Spectrum.{u}} (i : E ⟶ F) (hi : IsStrictCofibration i) (p : X ⟶ Y) (hp : Fib p)
    (sq : G.PullbackObjObj i p) :
    SimplicialModelFunctionComplex.IsKanFibration sq.π ∧
      (IsStableWeakEquivalence i ∨ IsStableWeakEquivalence p → SSetW.IsWeakEquivalence sq.π) := by
  have lift : ∀ {A B : SSet.{u}} (m : A ⟶ B), HasLiftingProperty m sq.π ↔
      HasLiftingProperty (Functor.PushoutObjObj.ofHasPushout tensorBif i m).ι p :=
    fun m => (adj.hasLiftingProperty_iff _ sq).symm
  constructor
  · have : fibrations SSet.{u} sq.π := by
      rw [← rlp_eq_of_wfs (trivialCofibrations SSet.{u}) (fibrations SSet.{u})]
      intro A B m hm
      obtain ⟨hm1, hm2⟩ := (mem_trivialCofibrations_iff m).1 hm
      have : Mono m := (SSet.modelCategoryQuillen.cofibration_iff m).1 hm1
      rw [lift]
      obtain ⟨h1, h2⟩ := pushoutProduct i hi m (Functor.PushoutObjObj.ofHasPushout tensorBif i m)
      exact hTC _ p h1 (RelativeCategoryHammocks.levelWeak_le_stableWeak
        (h2 (Or.inr ((KanQuillen.weakEquivalence_iff m).1 hm2)))) hp
    exact (SSet.modelCategoryQuillen.fibration_iff _).1 ((HomotopicalAlgebra.fibration_iff _).2 this)
  · intro hw
    have hI : SSet.modelCategoryQuillen.I.rlp sq.π := by
      intro A B m hm
      obtain ⟨n⟩ := hm
      rw [lift]
      rcases hw with hw | hw
      · exact hTC _ p (stablePushoutProduct_boundary i hi hw n _).1
          (stablePushoutProduct_boundary i hi hw n _).2 hp
      · exact hC _ p (pushoutProduct i hi _ _).1 hp hw
    obtain ⟨-, h⟩ := (mem_trivialFibrations_iff _).1 (KanQuillen.rlp_I_le_trivialFibrations _ hI)
    exact (KanQuillen.weakEquivalence_iff _).1 h

attribute [local instance] StrictSequentialSpectrumModel.StrictModel.strictModel spectrumSimplicial

/-- The specified simplicial structure on the stable model. -/
@[instance_reducible]
def stableSimplicialCategory : SimplicialCategory (TwoSidedNerveBarComparison.QLocalModel.QLoc stableData.{u}) :=
  inferInstanceAs (SimplicialCategory Spectrum.{u})

attribute [local instance] stableModelCategory stableSimplicialCategory

/-- Lifting in the stable model: stable trivial cofibrations against `Fib_Q`. -/
lemma stable_hTC {E F X Y : Spectrum.{u}} (i : E ⟶ F) (p : X ⟶ Y) (hi : IsStrictCofibration i)
    (hw : IsStableWeakEquivalence i) (hp : stableData.FibQ p) : HasLiftingProperty i p :=
  hp i ⟨hi, (wQ_iff i).2 hw⟩

/-- Lifting in the stable model: strict cofibrations against stable trivial `Fib_Q`-maps. -/
lemma stable_hC {E F X Y : Spectrum.{u}} (i : E ⟶ F) (p : X ⟶ Y) (hi : IsStrictCofibration i)
    (hp : stableData.FibQ p) (hw : IsStableWeakEquivalence p) : HasLiftingProperty i p := by
  have hT : trivialFibrations Spectrum.{u} p := by
    rw [← PointedSimplicialSetModel.QLocalData.fibQ_inf_wQ_eq stableData stableData_A4]
    exact ⟨hp, (wQ_iff p).2 hw⟩
  exact StrictSequentialSpectrumModel.StrictModel.lift_cof_trivFib i p hi hT

/-- **The stable model of sequential spectra is a simplicial model category** with the specified
enrichment, tensor and cotensor. -/
def stableSimplicialModelData :
    SimplicialModelFunctionComplex.SimplicialModelData (TwoSidedNerveBarComparison.QLocalModel.QLoc stableData.{u}) :=
  let S := OperadicCoendMonad.StrictSimplicial.simplicialModelData.{u}
  { factCof := qLocFactCof stableData stableData_A4 stableData_A5 stableData_A6
    factTrivCof := qLocFactTrivCof stableData stableData_A4 stableData_A5 stableData_A6
    tensor := S.tensor
    cotensor := S.cotensor
    tensorEquiv := S.tensorEquiv
    tensorEquiv_naturality_K := S.tensorEquiv_naturality_K
    tensorEquiv_naturality_B := S.tensorEquiv_naturality_B
    tensorEquiv_naturality_A := S.tensorEquiv_naturality_A
    cotensorEquiv := S.cotensorEquiv
    cotensorEquiv_naturality_K := S.cotensorEquiv_naturality_K
    cotensorEquiv_naturality_B := S.cotensorEquiv_naturality_B
    cotensorEquiv_naturality_A := S.cotensorEquiv_naturality_A
    tensorAssoc := S.tensorAssoc
    tensorUnit := S.tensorUnit
    tensorAssoc_naturality := S.tensorAssoc_naturality
    tensorUnit_naturality := S.tensorUnit_naturality
    sm7 := by
      intro A A' B B' i p hi hp sq
      have hi' : IsStrictCofibration i := (cofibration_iff i).1 hi
      have hp' : stableData.FibQ p := (fibration_iff p).1 hp
      obtain ⟨h1, h2⟩ := stableMappingArrow' tensorSHomAdj (fun p => stableData.FibQ p)
        stable_hTC stable_hC i hi' p hp' sq
      refine ⟨h1, fun hw => h2 ?_⟩
      rcases hw with hw | hw
      · exact Or.inl ((wQ_iff i).1 ((weakEquivalence_iff i).1 hw))
      · exact Or.inr ((wQ_iff p).1 ((weakEquivalence_iff p).1 hw)) }

end StableAdams.GammaSpaceHomotopyTheory.SequentialStableModelStructure
