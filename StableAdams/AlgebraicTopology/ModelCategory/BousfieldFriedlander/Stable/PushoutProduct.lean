module

public import StableAdams.AlgebraicTopology.Spectra.Sequential.StableHomotopyGroup.Basic
public import StableAdams.AlgebraicTopology.ModelCategory.BousfieldFriedlander.Strict.TensorCotensor
import Mathlib.CategoryTheory.LiftingProperties.ParametrizedAdjunction
import StableAdams.AlgebraicTopology.Spectra.Sequential.StableHomotopyGroup.StableWeakEquivalence
import StableAdams.AlgebraicTopology.ModelCategory.BousfieldFriedlander.Strict.TrivialCofibration
import StableAdams.AlgebraicTopology.Spectra.Sequential.MayerVietoris.Exactness
import StableAdams.AlgebraicTopology.ModelCategory.BousfieldFriedlander.Stable.TensorInvariance
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# `stable-sequential-pushout-product-axiom`

With the specified enrichment `mapSSet`, tensor `tensorBif` and their parametrized adjunction
`tensorMapAdj`:

* **boundary clause** (`stablePushoutProduct_boundary`): for a strict cofibration `i : E ⟶ F`
  which is stable weak and every boundary inclusion `j : ∂Δ[m] ⟶ Δ[m]`, `i □ j` is a strict
  cofibration and stable weak (stable excision for the level-mono pushout defining the source of
  `i □ j`, `stable-finite-face-tensor-invariance` for `i ⊗ ∂Δ[m]`, `i ⊗ Δ[m]`, and
  two-out-of-three);
* **simplicial model axiom** (`stableMappingArrow`): for any class of "fibrations" having the
  right lifting property against the strict cofibrations that are stable weak, and whose stable
  weak members have the right lifting property against all strict cofibrations — which is what
  the lifting axioms of any model structure with the strict cofibrations and the stable weak
  equivalences provide — the mapping-complex arrow
  `Map(F, X) ⟶ Map(E, X) ×_{Map(E, Y)} Map(F, Y)` of a strict cofibration `i` and a fibration
  `p` is a Kan fibration, and a weak equivalence if `i` or `p` is stable weak.
-/

open CategoryTheory Limits MorphismProperty HomotopicalAlgebra Opposite MonoidalCategory Simplicial

universe u

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.StablePushoutMayerVietoris

open PtSSet Spectrum SignedWordHammockDiagram.StrictSimplicial

attribute [local instance] KanQuillen.modelCategory

theorem mono_tensorMapRight (X : Spectrum.{u}) {K L : SSet.{u}} (t : K ⟶ L) [Mono t] (n : ℕ) :
    Mono (toSSet.map ((tensorMapRight X t).f n)) := by
  have : Mono (plus.map t) :=
    (DegreewiseHammockComparison.StrictDet.mono_toSSet_iff _).1 (PointedSimplicialSetModel.PointedModel.mono_plus_map t)
  exact (DegreewiseHammockComparison.StrictDet.mono_toSSet_iff _).2 (PtSSet.mono_smashMap_id (X.E n) (plus.map t))

/-- **The boundary clause.** -/
theorem stablePushoutProduct_boundary {E F : Spectrum.{u}} (i : E ⟶ F)
    (hi : IsStrictCofibration i) (hw : IsStableWeakEquivalence i) (m : ℕ)
    (sq : tensorBif.PushoutObjObj i (∂Δ[m] : (Δ[m] : SSet.{u}).Subcomplex).ι) :
    IsStrictCofibration sq.ι ∧ IsStableWeakEquivalence sq.ι := by
  refine ⟨(pushoutProduct i hi _ sq).1, ?_⟩
  have : ∀ n, Mono (toSSet.map (((tensorBif.obj E).map
      (∂Δ[m] : (Δ[m] : SSet.{u}).Subcomplex).ι).f n)) :=
    mono_tensorMapRight E (∂Δ[m] : (Δ[m] : SSet.{u}).Subcomplex).ι
  have hK : IsStableWeakEquivalence (tensorMapLeft i (∂Δ[m] : SSet.{u})) :=
    stableFiniteFaceTensorInvariance.2.2 m i hw
  have hL : RelativeCategoryHammocks.stableWeakEquivalences (tensorMapLeft i (Δ[m] : SSet.{u})) :=
    stableFiniteFaceTensorInvariance.2.1 m i hw
  have hr : RelativeCategoryHammocks.stableWeakEquivalences sq.inr :=
    sequentialStableMonoPushoutExcision ((tensorBif.obj E).map _) ((tensorBif.map i).app _)
      sq.inl sq.inr sq.isPushout hK
  have hc : RelativeCategoryHammocks.stableWeakEquivalences (sq.inr ≫ sq.ι) := by
    rw [sq.inr_ι]; exact hL
  exact RelativeCategoryHammocks.stableWeakEquivalences.of_precomp _ _ hr hc

/-- **The simplicial model axiom for the stable classes**, for any class `Fib` with the lifting
properties of the fibrations of a model structure whose cofibrations are the strict cofibrations
and whose weak equivalences are the stable weak equivalences. -/
theorem stableMappingArrow (Fib : ∀ {X Y : Spectrum.{u}}, (X ⟶ Y) → Prop)
    (hTC : ∀ {E F X Y : Spectrum.{u}} (i : E ⟶ F) (p : X ⟶ Y), IsStrictCofibration i →
      IsStableWeakEquivalence i → Fib p → HasLiftingProperty i p)
    (hC : ∀ {E F X Y : Spectrum.{u}} (i : E ⟶ F) (p : X ⟶ Y), IsStrictCofibration i →
      Fib p → IsStableWeakEquivalence p → HasLiftingProperty i p)
    {E F X Y : Spectrum.{u}} (i : E ⟶ F) (hi : IsStrictCofibration i) (p : X ⟶ Y) (hp : Fib p)
    (sq : mapSSetBifunctor.PullbackObjObj i p) :
    SimplicialModelFunctionComplex.IsKanFibration sq.π ∧
      (IsStableWeakEquivalence i ∨ IsStableWeakEquivalence p → SSetW.IsWeakEquivalence sq.π) := by
  have lift : ∀ {A B : SSet.{u}} (m : A ⟶ B), HasLiftingProperty m sq.π ↔
      HasLiftingProperty (Functor.PushoutObjObj.ofHasPushout tensorBif i m).ι p :=
    fun m => (tensorMapAdj.hasLiftingProperty_iff _ sq).symm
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

end StableAdams.GammaSpaceHomotopyTheory.StablePushoutMayerVietoris
