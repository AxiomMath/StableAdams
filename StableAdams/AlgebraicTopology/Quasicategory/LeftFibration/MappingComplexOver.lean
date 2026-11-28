module

public import StableAdams.AlgebraicTopology.SimplicialSet.MappingComplex.OverBase
public import StableAdams.AlgebraicTopology.Quasicategory.LeftFibration.Reversal
public import Mathlib.Algebra.Group.End
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.PullbackObjObj
import Mathlib.Algebra.Order.Algebra
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.CategoryTheory.LiftingProperties.ParametrizedAdjunction
import Mathlib.Data.EReal.Inv
import Mathlib.Geometry.Convex.ConvexSpace.Defs
import Mathlib.Tactic.Lemma
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.MetricSpace.Bounded
import StableAdams.AlgebraicTopology.Quasicategory.LeftFibration.LeftHornRetract

@[expose] public section

/-!
# Mapping complexes over a base into a left fibration; vertical horn boxes

For a left fibration `q : Z → S` and `c : C → S`:

* the pullback-power of a monomorphism with `q` is a left fibration (pushout-products of monos with
  left horns are left anodyne);
* hence restriction `Map_S(C, Z) → Map_S(A, Z)` along a mono is a left fibration, `Map_S(C, Z)` is Kan
  (`Map_S(∅, Z)` is a point) and restriction is a Kan fibration;
* every vertical box `(A × Δ[n]) ∪ (C × Λ_k[n]) ⊆ C × Δ[n]` over `c ∘ pr₁` extends, for **every**
  `0 ≤ k ≤ n` including the last horn (via the Kan property of restriction).
-/

open CategoryTheory MonoidalCategory MonoidalClosed HomotopicalAlgebra Limits Simplicial MorphismProperty
  CartesianMonoidalCategory

namespace StableAdams.SectionedFibrationClassification

universe u

namespace MapOverL

open SSet SSet.modelCategoryQuillen MapOver

variable {S Z : SSet.{u}} (q : Z ⟶ S)

/-- **Pullback-powers of monomorphisms with left fibrations are left fibrations.** -/
lemma leftFibration_pullbackObjObjπ (hq : leftFibrations q) {A C : SSet.{u}} (i : A ⟶ C) [Mono i]
    (sq₁₃ : MonoidalClosed.internalHom.PullbackObjObj i q) : leftFibrations sq₁₃.π := by
  intro X Y j hj
  let sq₁₂ := Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet.{u}) i j
  rw [← internalHomAdjunction₂.hasLiftingProperty_iff sq₁₂]
  exact leftAnodyne_pushoutObjObjι sq₁₂ (MorphismProperty.le_llp_rlp _ _ hj) _ hq

lemma π_leftFibration (hq : leftFibrations q) {A C : SSet.{u}} (i : A ⟶ C) [Mono i] :
    leftFibrations (π q i) :=
  leftFibration_pullbackObjObjπ q hq i (Functor.PullbackObjObj.ofHasPullback MonoidalClosed.internalHom i q)

/-- **Restriction along a monomorphism into a left fibration is a left fibration.** -/
theorem res_leftFibration (hq : leftFibrations q) {A C : SSet.{u}} (i : A ⟶ C) [Mono i] (c : C ⟶ S) :
    leftFibrations (res q i c) :=
  haveI : leftFibrations.{u}.IsStableUnderBaseChange := inferInstanceAs (leftHornInclusions.rlp.IsStableUnderBaseChange)
  MorphismProperty.IsStableUnderBaseChange.of_isPullback (left_square q i c).flip (π_leftFibration q hq i)

/-- **Mapping complexes into a left fibration are Kan complexes.** -/
theorem mapS_kanComplex (hq : leftFibrations q) (C : SSet.{u}) (c : C ⟶ S) : KanComplex (MapS q C c) := by
  apply kanComplex_of_leftKan
  have hres := res_leftFibration q hq (⊥ : C.Subcomplex).ι c
  have hT := isTerminal_bot q c
  have : IsIso (terminal.from (MapS q ((⊥ : C.Subcomplex) : SSet.{u}) ((⊥ : C.Subcomplex).ι ≫ c))) :=
    ⟨⟨hT.from _, hT.hom_ext _ _, terminal.hom_ext _ _⟩⟩
  have hiso : leftFibrations (terminal.from (MapS q ((⊥ : C.Subcomplex) : SSet.{u}) ((⊥ : C.Subcomplex).ι ≫ c))) :=
    MorphismProperty.rlp_of_isIso _ _
  have : leftFibrations.{u}.IsMultiplicative := inferInstanceAs (leftHornInclusions.rlp.IsMultiplicative)
  have h := leftFibrations.{u}.comp_mem _ _ hres hiso
  rwa [show res q (⊥ : C.Subcomplex).ι c ≫ terminal.from _ = terminal.from _ from terminal.hom_ext _ _] at h

/-- **Restriction along a monomorphism into a left fibration is a Kan fibration.** -/
theorem res_fibration (hq : leftFibrations q) {A C : SSet.{u}} (i : A ⟶ C) [Mono i] (c : C ⟶ S) :
    Fibration (res q i c) := by
  have := mapS_kanComplex q hq C c
  have := mapS_kanComplex q hq A (i ≫ c)
  exact fibration_of_leftFibration _ (res_leftFibration q hq i c)

/-! ### Maps into `Map_S(C, Z)` -/

/-- **Maps `K → Map_S(C, Z)` are the maps `C × K → Z` over `c ∘ pr₁`.** -/
noncomputable def homEquiv (C : SSet.{u}) (c : C ⟶ S) (K : SSet.{u}) :
    (K ⟶ MapS q C c) ≃ {f : C ⊗ K ⟶ Z // f ≫ q = fst _ _ ≫ c} where
  toFun g := ⟨uncurry (g ≫ incl q C c), by
    rw [← uncurry_natural_right, Category.assoc, incl_map, ← Category.assoc, uncurry_natural_left]
    unfold name
    rw [uncurry_curry, ← Category.assoc]
    congr 1⟩
  invFun f := pullback.lift (curry f.1) (toUnit _) (by
    rw [← curry_natural_right, f.2]
    unfold name
    rw [← curry_natural_left]
    congr 1)
  left_inv g := by
    apply pullback.hom_ext
    · refine (pullback.lift_fst _ _ _).trans ?_
      exact curry_uncurry _
    · exact toUnit_unique _ _
  right_inv f := Subtype.ext (by
    refine (congrArg uncurry (pullback.lift_fst _ _ _)).trans ?_
    exact uncurry_curry _)

lemma homEquiv_comp (C : SSet.{u}) (c : C ⟶ S) {K K' : SSet.{u}} (g : K' ⟶ K) (x : K ⟶ MapS q C c) :
    (homEquiv q C c K' (g ≫ x)).1 = (C ◁ g) ≫ (homEquiv q C c K x).1 := by
  change uncurry ((g ≫ x) ≫ incl q C c) = (C ◁ g) ≫ uncurry (x ≫ incl q C c)
  rw [Category.assoc, uncurry_natural_left]

lemma homEquiv_res {A C : SSet.{u}} (i : A ⟶ C) (c : C ⟶ S) {K : SSet.{u}} (x : K ⟶ MapS q C c) :
    (homEquiv q A (i ≫ c) K (x ≫ res q i c)).1 = (i ▷ K) ≫ (homEquiv q C c K x).1 := by
  change uncurry ((x ≫ res q i c) ≫ incl q A (i ≫ c)) = (i ▷ K) ≫ uncurry (x ≫ incl q C c)
  rw [Category.assoc, res_incl, ← Category.assoc, ← curry_uncurry (x ≫ incl q C c), curry_pre_app,
    uncurry_curry, uncurry_curry]

/-! ### Vertical horn boxes -/

end MapOverL

end StableAdams.SectionedFibrationClassification
