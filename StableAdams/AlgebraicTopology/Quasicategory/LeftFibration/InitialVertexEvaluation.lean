module

public import StableAdams.AlgebraicTopology.Quasicategory.RightFibration.LastVertex
public import StableAdams.AlgebraicTopology.Quasicategory.LeftFibration.LeftAnodyne
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.Basic
public import StableAdams.AlgebraicTopology.Quasicategory.RightFibration.ContractibleFiber
public import StableAdams.AlgebraicTopology.SimplicialSet.MappingComplex.OverBase
import Mathlib.AlgebraicTopology.SimplicialSet.PushoutProduct
import Mathlib.CategoryTheory.LiftingProperties.ParametrizedAdjunction
import Mathlib.CategoryTheory.Monoidal.Mon
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.SimplicialNerve.Horn.FaceThroughInterval
import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.TrivialFibrationLifting
import StableAdams.AlgebraicTopology.Quasicategory.LeftFibration.KanFiber
import StableAdams.AlgebraicTopology.Quasicategory.LeftFibration.LeftHornRetract
import StableAdams.AlgebraicTopology.Quasicategory.LeftFibration.MappingComplexOver
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Initial-vertex evaluation for left fibrations

The initial vertex `{0} ↪ Δ[m]` is a retract of the initial cylinder
`(Δ[m] × {0}) ∪ ({0} × Δ[1]) ↪ Δ[m] × Δ[1]` (via `x ↦ (x, 1)` and `h(x, 0) = 0`, `h(x, 1) = x`), hence
left anodyne. Restriction along a left anodyne monomorphism into a left fibration lifts every
monomorphism. `Map_S(Δ[0], Z)` over a vertex `b` is the strict fiber `Z_b`. Consequently evaluation at
the initial vertex `Map_S((Δ[m], σ), Z) → Z_{σ(0)}` is an actual trivial Kan fibration.
-/

open CategoryTheory MonoidalCategory MonoidalClosed HomotopicalAlgebra Limits Simplicial MorphismProperty
  CartesianMonoidalCategory

namespace StableAdams.SectionedFibrationClassification

universe u

namespace MapOverL

open SSet SSet.modelCategoryQuillen MapOver

variable (m : ℕ)

/-- The initial vertex `Δ[0] → Δ[m]`. -/
noncomputable abbrev firstV : (Δ[0] : SSet.{u}) ⟶ Δ[m] := SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ 0)

/-- The contraction `h : Δ[m] × Δ[1] → Δ[m]`, `h(x, 0) = 0`, `h(x, 1) = x`. -/
def contr0 : (Δ[m] : SSet.{u}) ⊗ Δ[1] ⟶ Δ[m] where
  app U := ↾fun xt => stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk
    ⟨fun k => if (stdSimplex.objEquiv xt.2).toOrderHom k = 0 then 0 else (stdSimplex.objEquiv xt.1).toOrderHom k,
      fun a b hab => by
        dsimp only
        by_cases h1 : (stdSimplex.objEquiv xt.2).toOrderHom a = 0
        · rw [ite_eq_left h1]; exact Fin.zero_le _
        · rw [ite_eq_right h1]
          by_cases h2 : (stdSimplex.objEquiv xt.2).toOrderHom b = 0
          · exfalso
            have := (stdSimplex.objEquiv xt.2).toOrderHom.monotone hab
            rw [h2] at this
            exact h1 (le_antisymm this (Fin.zero_le _))
          · rw [ite_eq_right h2]; exact (stdSimplex.objEquiv xt.1).toOrderHom.monotone hab⟩)
  naturality U V θ := by
    ext xt
    rfl

/-- The point `(0, 1)` of the initial cylinder. -/
noncomputable def ptMap0 : (Δ[0] : SSet.{u}) ⟶ (Δ[m] : SSet.{u}) ⊗ Δ[1] :=
  CartesianMonoidalCategory.lift (firstV m) (SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1))

/-- `x ↦ (x, 1)`. -/
noncomputable def oneSec : (Δ[m] : SSet.{u}) ⟶ (Δ[m] : SSet.{u}) ⊗ Δ[1] :=
  CartesianMonoidalCategory.lift (𝟙 _) (SSet.stdSimplex.map (SimplexCategory.const ⦋m⦌ ⦋1⦌ 1))

/-- The initial cylinder of the initial vertex. -/
noncomputable abbrev cyl0 : ((Δ[m] : SSet.{u}) ⊗ Δ[1]).Subcomplex :=
  (Subcomplex.range (firstV.{u} m)).unionProd (Λ[1, 0] : (Δ[1] : SSet.{u}).Subcomplex)

lemma ptMap0_mem {U : SimplexCategoryᵒᵖ} (x : (Δ[0] : SSet.{u}).obj U) : (ptMap0 m).app U x ∈ (cyl0.{u} m).obj U :=
  (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr ⟨x, rfl⟩)

/-- The constant simplex at the initial vertex. -/
noncomputable def firstS (U : SimplexCategoryᵒᵖ) : (Δ[m] : SSet.{u}).obj U :=
  stdSimplex.objEquiv.symm (SimplexCategory.const _ _ 0)

lemma contr0_cyl {U : SimplexCategoryᵒᵖ} (xt : ((Δ[m] : SSet.{u}) ⊗ Δ[1]).obj U) (h : xt ∈ (cyl0.{u} m).obj U) :
    (contr0 m).app U xt = firstS m U := by
  apply stdSimplex.objEquiv.injective
  ext k : 3
  change (if (stdSimplex.objEquiv xt.2).toOrderHom k = 0 then 0 else (stdSimplex.objEquiv xt.1).toOrderHom k) =
    (0 : Fin (m + 1))
  rcases (Subcomplex.mem_unionProd_iff _ _ _).1 h with h1 | ⟨y, hy⟩
  · rw [CubeNerve.mem_horn10] at h1
    rw [h1]
    exact ite_eq_left rfl
  · split_ifs
    · rfl
    · rw [← hy]
      rfl

/-- **The initial vertex is a retract of its initial cylinder.** -/
noncomputable def firstRetract : RetractArrow (firstV.{u} m) (cyl0.{u} m).ι where
  i := Arrow.homMk (Subcomplex.lift (ptMap0 m) (by rintro U _ ⟨x, rfl⟩; exact ptMap0_mem m x)) (oneSec m) rfl
  r := Arrow.homMk (MapOver.toPt _) (contr0 m) (by
    ext U x
    refine Eq.trans ?_ (contr0_cyl m x.1 x.2).symm
    rfl)
  retract := by
    apply Arrow.hom_ext
    · ext U x
      apply stdSimplex.objEquiv.injective
      ext k : 3
      exact Subsingleton.elim (α := Fin 1) _ _
    · ext U x
      apply stdSimplex.objEquiv.injective
      ext k : 3
      change (if (1 : Fin 2) = 0 then 0 else (stdSimplex.objEquiv x).toOrderHom k) =
        (stdSimplex.objEquiv x).toOrderHom k
      rw [ite_eq_right (by decide)]

/-- **The initial vertex `{0} ↪ Δ[m]` is left anodyne.** -/
theorem firstV_leftAnodyne : leftAnodyne (firstV.{u} m) :=
  haveI : leftAnodyne.{u}.IsStableUnderRetracts := inferInstanceAs (leftFibrations.llp.IsStableUnderRetracts)
  MorphismProperty.of_retract (firstRetract m)
    (leftAnodyne_leftCylinder (Subcomplex.range (firstV.{u} m)).ι
      (Subcomplex.unionProd.pushoutObjObj (Subcomplex.range (firstV.{u} m)) (Λ[1, 0] : (Δ[1] : SSet.{u}).Subcomplex)))

instance : Mono (firstV.{u} m) := by
  rw [NatTrans.mono_iff_mono_app]
  intro U
  rw [mono_iff_injective]
  intro x y _
  apply stdSimplex.objEquiv.injective
  ext k : 3
  exact Subsingleton.elim (α := Fin 1) _ _

variable {S Z : SSet.{u}} (q : Z ⟶ S)

/-- **Restriction along a left anodyne monomorphism into a left fibration lifts every monomorphism.** -/
theorem res_rlp_mono_left (hq : leftFibrations q) {A C : SSet.{u}} (i : A ⟶ C) [Mono i] (hi : leftAnodyne i)
    (c : C ⟶ S) : (monomorphisms SSet.{u}).rlp (res q i c) := by
  refine MorphismProperty.IsStableUnderBaseChange.of_isPullback (left_square q i c).flip ?_
  intro X Y j hj
  have : Mono j := hj
  let sq₁₂ := Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet.{u}) i j
  change HasLiftingProperty j (Functor.PullbackObjObj.ofHasPullback MonoidalClosed.internalHom i q).π
  rw [← internalHomAdjunction₂.hasLiftingProperty_iff sq₁₂]
  exact leftAnodyne_pushoutObjObjι' sq₁₂ hi _ hq

/-- **Initial-vertex evaluation lifts every monomorphism**: `Map_S((Δ[m], σ), Z) → Map_S((Δ[0], σ(0)), Z)`. -/
theorem initialEval_rlp_mono (hq : leftFibrations q) (σ : (Δ[m] : SSet.{u}) ⟶ S) :
    (monomorphisms SSet.{u}).rlp (res q (firstV.{u} m) σ) :=
  res_rlp_mono_left q hq (firstV m) (firstV_leftAnodyne m) σ

/-! ### `Map_S(Δ[0], Z)` is the strict fiber -/

lemma snd_lift_toPt (M : SSet.{u}) : snd (Δ[0] : SSet.{u}) M ≫ lift (MapOver.toPt M) (𝟙 M) = 𝟙 _ :=
  CartesianMonoidalCategory.hom_ext _ _ (ProductCone.toPt_ext _ _) (by simp)

variable (c : (Δ[0] : SSet.{u}) ⟶ S)

lemma comp_c {W : SSet.{u}} (g : W ⟶ Δ[0]) : g ≫ c = SSet.const (SSet.yonedaEquiv c) := by
  conv_lhs => rw [← Equiv.symm_apply_apply SSet.yonedaEquiv c]
  exact ContrFiber.comp_yonedaEquiv_symm g _

lemma name_eq : MapOver.name c = curry ((ρ_ (Δ[0] : SSet.{u})).hom ≫ c) := rfl

/-- The fiber over `c` as a map into `Map_S(Δ[0], Z)`. -/
noncomputable def ofFib : (ContrFiber.fib q (SSet.yonedaEquiv c) : SSet.{u}) ⟶ MapS q Δ[0] c :=
  pullback.lift (curry (snd _ _ ≫ (ContrFiber.fib q (SSet.yonedaEquiv c)).ι)) (toUnit _) (by
    apply uncurry_injective
    rw [uncurry_natural_right, uncurry_curry, uncurry_natural_left, name_eq, uncurry_curry, Category.assoc,
      ContrFiber.fib_ι_q, SSet.comp_const, ← Category.assoc, comp_c])

/-- `Map_S(Δ[0], Z)` as a map into the fiber over `c`. -/
noncomputable def toFib : MapS q Δ[0] c ⟶ (ContrFiber.fib q (SSet.yonedaEquiv c) : SSet.{u}) :=
  ContrFiber.fibLift q (SSet.yonedaEquiv c) (lift (MapOver.toPt _) (𝟙 _) ≫ uncurry (incl q Δ[0] c)) (by
    have hn : uncurry (MapOver.name c) = (ρ_ (Δ[0] : SSet.{u})).hom ≫ c := uncurry_curry _
    rw [Category.assoc, ← uncurry_natural_right, incl_map, uncurry_natural_left, hn]
    simp only [← Category.assoc]
    exact comp_c c _)

lemma ofFib_lift : ofFib q c ≫ lift (MapOver.toPt _) (𝟙 _) =
    lift (MapOver.toPt _) (𝟙 _) ≫ ((Δ[0] : SSet.{u}) ◁ ofFib q c) :=
  CartesianMonoidalCategory.hom_ext _ _ (ProductCone.toPt_ext _ _) (by simp)

/-- **`Map_S(Δ[0], Z)` over `c` is the strict fiber `Z_c`.** -/
noncomputable def mapSZeroIso : MapS q Δ[0] c ≅ (ContrFiber.fib q (SSet.yonedaEquiv c) : SSet.{u}) where
  hom := toFib q c
  inv := ofFib q c
  hom_inv_id := by
    apply pullback.hom_ext
    · rw [Category.assoc, ofFib, pullback.lift_fst, Category.id_comp, ← curry_natural_left]
      change curry ((Δ[0] : SSet.{u}) ◁ toFib q c ≫ snd _ _ ≫ (ContrFiber.fib q _).ι) = _
      rw [whiskerLeft_snd_assoc]
      change curry (snd _ _ ≫ lift (MapOver.toPt _) (𝟙 _) ≫ uncurry (incl q Δ[0] c)) = _
      rw [← Category.assoc, snd_lift_toPt, Category.id_comp, curry_uncurry]
    · exact toUnit_unique _ _
  inv_hom_id := by
    rw [← cancel_mono (ContrFiber.fib q (SSet.yonedaEquiv c)).ι, Category.assoc]
    change ofFib q c ≫ lift (MapOver.toPt _) (𝟙 _) ≫ uncurry (incl q Δ[0] c) = _
    rw [← Category.assoc, ofFib_lift, Category.assoc, ← uncurry_natural_left, ofFib, pullback.lift_fst,
      uncurry_curry, ← Category.assoc, lift_snd, Category.id_comp]

end MapOverL

open MapOverL MapOver SSet SSet.modelCategoryQuillen StableAdams.GammaSpaceHomotopyTheory KQ in
/-- **Left-fibration mapping objects and initial evaluation** (assembled): for a left fibration
`p : Z → N B`, restriction `Map_{NB}(C, Z) → Map_{NB}(A, Z)` along every mono over `N B` is a Kan
fibration; every mapping object and every strict fiber `Z_b` is Kan; and for every `σ : Δ[m] → N B`
evaluation at the initial vertex `Map_{NB}((Δ[m], σ), Z) → Z_{σ(0)}` (restriction to `{0}` followed
by the identification `Map_{NB}((Δ[0], σ(0)), Z) ≅ Z_{σ(0)}`) lifts every monomorphism: it is an actual
trivial Kan fibration (a Kan fibration and a Kan–Quillen weak equivalence). -/
theorem left_fibration_mapping_kan_and_initial_evaluation {B : Type u} [SmallCategory B] {Z : SSet.{u}}
    (p : Z ⟶ nerve B) (hp : leftFibrations p) :
    (∀ {A C : SSet.{u}} (j : A ⟶ C) [Mono j] (c : C ⟶ nerve B), Fibration (res p j c)) ∧
    (∀ (C : SSet.{u}) (c : C ⟶ nerve B), KanComplex (MapS p C c)) ∧
    (∀ b : (nerve B) _⦋0⦌, KanComplex (ContrFiber.fib p b : SSet.{u})) ∧
    ∀ (m : ℕ) (σ : (Δ[m] : SSet.{u}) ⟶ nerve B),
      let ev := res p (firstV.{u} m) σ ≫ (mapSZeroIso p (firstV m ≫ σ)).hom
      (MorphismProperty.monomorphisms SSet.{u}).rlp ev ∧ J.rlp ev ∧ SSetW.IsWeakEquivalence ev := by
  refine ⟨fun j _ c => res_fibration p hp j c, fun C c => mapS_kanComplex p hp C c,
    fun b => LeftFibTot.fib_kan p hp b, fun m σ => ?_⟩
  have h : (MorphismProperty.monomorphisms SSet.{u}).rlp
      (res p (firstV.{u} m) σ ≫ (mapSZeroIso p (firstV m ≫ σ)).hom) :=
    MorphismProperty.comp_mem _ _ _ (initialEval_rlp_mono m p hp σ) (MorphismProperty.rlp_of_isIso _ _)
  exact ⟨h, trivialFibration_of_rlp_mono _ h⟩

end StableAdams.SectionedFibrationClassification
