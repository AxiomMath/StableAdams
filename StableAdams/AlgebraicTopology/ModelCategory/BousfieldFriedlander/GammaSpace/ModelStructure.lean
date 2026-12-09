module

public import StableAdams.AlgebraicTopology.ModelCategory.BousfieldFriedlander.GammaSpace.Retracts
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Finite
public import Mathlib.Tactic.Lemma
public import StableAdams.AlgebraicTopology.SimplicialSet.WeakHomotopyEquivalence.PushoutGluing
public import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.Properness
public import StableAdams.AlgebraicTopology.ModelCategory.BousfieldFriedlander.GammaSpace.Factorization.Lifting
public import StableAdams.AlgebraicTopology.ModelCategory.BousfieldFriedlander.GammaSpace.Factorization.Functorial
public import StableAdams.AlgebraicTopology.ModelCategory.BousfieldFriedlander.GammaSpace.Limits
public import StableAdams.AlgebraicTopology.ModelCategory.BousfieldFriedlander.GammaSpace.TrivialClass
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The strict Bousfield–Friedlander model on reduced Γ-diagrams

Record `bf-strict-reduced-gamma-model` (model-category part). `bfModel` is a
`HomotopicalAlgebra.ModelCategory` structure on `StableAdams.GammaSpaceHomotopyTheory.GammaSpace` whose classes are
*literally* `BFCof` (relative-skeleton predicate: every positive-rank `λₙ` a pointed
`Σₙ`-cofibration), `BFFib` (relative-coskeleton predicate: every `μₙ` an underlying Kan fibration)
and `BFWeak` (objectwise Kan–Quillen weak equivalences). It is not the projective structure: the
fibrations are not merely objectwise.

* CM1: all small limits and colimits (`Limits.lean`, pointwise);
* CM2: objectwise two-out-of-three;
* CM3: retract closure (`Retracts.lean`);
* CM4: Phase-2 lifting (`bf_lift_cof_trivFib`, `bf_lift_trivCof_fib`);
* CM5: the Phase-2 functorial factorizations `bfFactCof`, `bfFactTriv`;
* properness: pushouts/pullbacks are objectwise, BF cofibrations are objectwise monos and BF
  fibrations objectwise Kan fibrations; Kan–Quillen left/right properness (`SimplicialModelFunctionComplex`, `PuncturedCellRetraction`).
-/

open CategoryTheory Limits StableAdams.GammaSpaceHomotopyTheory HomotopicalAlgebra

universe u

namespace StableAdams.SectionedFibrationClassification.BFGamma

open PointedSimplicialSetModel.PointedModel

/-- Weak equivalences of the BF model. -/
@[instance_reducible] def bfWeq : CategoryWithWeakEquivalences GammaSpace.{u} := ⟨BFWeak⟩
/-- Fibrations of the BF model. -/
@[instance_reducible] def bfFibs : CategoryWithFibrations GammaSpace.{u} := ⟨BFFib⟩
/-- Cofibrations of the BF model. -/
@[instance_reducible] def bfCofs : CategoryWithCofibrations GammaSpace.{u} := ⟨BFCof⟩

attribute [local instance] bfWeq bfFibs bfCofs

/-- **The strict BF model category on reduced Γ-diagrams.** -/
@[instance_reducible] noncomputable def bfModel : ModelCategory GammaSpace.{u} where
  categoryWithFibrations := bfFibs
  categoryWithCofibrations := bfCofs
  categoryWithWeakEquivalences := bfWeq
  cm1a := inferInstance
  cm1b := inferInstance
  cm2 := bfWeak_twoOutOfThree
  cm3a := bfWeak_isStableUnderRetracts
  cm3b := bfFib_isStableUnderRetracts
  cm3c := bfCof_isStableUnderRetracts
  cm4a i p hi hw hp := bf_lift_trivCof_fib i p hi.mem hw.mem hp.mem
  cm4b i p hi hp hw := bf_lift_cof_trivFib i p hi.mem hp.mem hw.mem
  cm5a := ⟨fun f => ⟨bfFactTriv.factorizationData f⟩⟩
  cm5b := ⟨fun f => ⟨bfFactCof.factorizationData f⟩⟩

attribute [local instance] bfModel

lemma bfModel_weakEquivalences : weakEquivalences GammaSpace.{u} = BFWeak.{u} := rfl
lemma bfModel_fibrations : fibrations GammaSpace.{u} = BFFib.{u} := rfl
lemma bfModel_cofibrations : cofibrations GammaSpace.{u} = BFCof.{u} := rfl

/-- The objectwise evaluation `GammaSpace ⥤ SSet` at `S`. -/
abbrev evalU (S : StableAdams.GammaSpaceHomotopyTheory.FinPt) : GammaSpace.{u} ⥤ SSet.{u} :=
  (StableAdams.GammaSpaceHomotopyTheory.IsReduced.{u}).ι ⋙ (evaluation StableAdams.GammaSpaceHomotopyTheory.FinPt PtSSet.{u}).obj S ⋙ PtSSet.toSSet

instance (S : StableAdams.GammaSpaceHomotopyTheory.FinPt) : PreservesColimitsOfShape WalkingSpan (evalU.{u} S) := by
  dsimp [evalU]; infer_instance

instance (S : StableAdams.GammaSpaceHomotopyTheory.FinPt) : PreservesLimitsOfShape WalkingCospan (evalU.{u} S) := by
  dsimp [evalU]; infer_instance

/-- **Left properness** of the BF model. -/
instance bfModel_isLeftProper : ProperModelDerivedPullback.IsLeftProper GammaSpace.{u} where
  weakEquivalence_of_isPushout {A B X P t l r b} h ht hl := by
    rw [weakEquivalence_iff] at ht ⊢
    have hl' : BFCof l := (cofibration_iff l).1 hl
    intro S
    have hS := h.map (evalU.{u} S)
    have : Mono ((evalU.{u} S).map l) :=
      cofP_app_of_cof A.property X.property l.hom hl' S |> (cofP_iff _).1
    exact SimplicialModelFunctionComplex.isWeakEquivalence_of_isPushout_of_mono hS.flip (ht S)

open SSet.modelCategoryQuillen in
/-- **Right properness** of the BF model. -/
instance bfModel_isRightProper : ProperModelDerivedPullback.IsRightProper GammaSpace.{u} where
  weakEquivalence_of_isPullback {P X Y B fst snd f g} h hf hg := by
    rw [weakEquivalence_iff] at hf ⊢
    have hg' : BFFib g := (fibration_iff g).1 hg
    intro S
    have hS := h.map (evalU.{u} S)
    have : Fibration ((evalU.{u} S).map g) :=
      (SSet.modelCategoryQuillen.fibration_iff _).2 (fibP_app_of_fib Y.property B.property g.hom hg' S)
    exact PuncturedCellRetraction.isWeakEquivalence_of_isPullback_fibration hS (hf S)

end StableAdams.SectionedFibrationClassification.BFGamma
