module

public import Mathlib.AlgebraicTopology.SimplicialSet.TopAdj
public import Mathlib.Analysis.Convex.StdSimplex
import all Mathlib.Analysis.Convex.StdSimplex
import all Mathlib.Geometry.Convex.ConvexSpace.PathConnectedSpaceStdSimplex
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

@[expose] public section

/-!
# Compatibility with the set model of the standard simplex

Mathlib's topological simplex `SimplexCategory.toTop.obj n` is the universe lift of the structure
`Convexity.StdSimplex ℝ (Fin (n.len + 1))`. This project was written when it was the universe lift
of the set `stdSimplex ℝ (Fin (n.len + 1))`. This file supplies the homeomorphism between the two
models, its naturality, and set-model versions of the Mathlib declarations whose types changed:
`SimplexCategory.toTopSet`, `SimplexCategory.toTopHomeoSet`, `TopCat.toSSetObjEquivSet`.
-/

set_option linter.deprecated false

noncomputable section

open CategoryTheory Convexity Opposite

open scoped Simplicial

universe u

instance stdSimplex.instUniqueFinZeroLenAddOne : Unique (stdSimplex ℝ (Fin (⦋0⦌.len + 1))) :=
  inferInstanceAs (Unique (stdSimplex ℝ (Fin 1)))

instance stdSimplex.instUniqueFinZeroAddOne : Unique (stdSimplex ℝ (Fin (0 + 1))) :=
  inferInstanceAs (Unique (stdSimplex ℝ (Fin 1)))

namespace Convexity.StdSimplex

/-- The structure model of the standard simplex on a finite type is homeomorphic to the set
model `stdSimplex ℝ M`. -/
def toStdSimplexSet (M : Type*) [Fintype M] : StdSimplex ℝ M ≃ₜ _root_.stdSimplex ℝ M where
  toFun w := ⟨w.weights, fun i ↦ w.weights_nonneg i, w.total_of_fintype⟩
  invFun x :=
    { weights := Finsupp.equivFunOnFinite.symm x.1
      nonneg := fun i ↦ by simpa using x.2.1 i
      total := by simpa [Finsupp.sum_fintype] using x.2.2 }
  left_inv w := by ext; simp
  right_inv x := by ext; simp
  continuous_toFun :=
    Continuous.subtype_mk (isEmbedding_toFun_comp_weights ℝ M).continuous _
  continuous_invFun := by
    rw [(isEmbedding_toFun_comp_weights ℝ M).continuous_iff]
    exact continuous_subtype_val.congr fun x ↦ by ext; simp

@[simp]
lemma toStdSimplexSet_apply {M : Type*} [Fintype M] (w : StdSimplex ℝ M) (i : M) :
    toStdSimplexSet M w i = w.weights i := rfl

lemma coe_toStdSimplexSet {M : Type*} [Fintype M] (w : StdSimplex ℝ M) :
    (toStdSimplexSet M w : M → ℝ) = w.weights := rfl

@[simp]
lemma toStdSimplexSet_symm_weights_apply {M : Type*} [Fintype M] (x : _root_.stdSimplex ℝ M)
    (i : M) : ((toStdSimplexSet M).symm x).weights i = x i := rfl

lemma toStdSimplexSet_map {M N : Type*} [Fintype M] [Fintype N] (f : M → N)
    (w : StdSimplex ℝ M) :
    toStdSimplexSet N (map f w) = _root_.stdSimplex.map f (toStdSimplexSet M w) := by
  classical
  ext y
  rw [toStdSimplexSet_apply, _root_.stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply,
    weights_map, Finsupp.mapDomain_fintype, Finsupp.coe_finsetSum, Finset.sum_apply,
    ← Finset.sum_eq_of_subset (s₁ := {x | f x = y}) (by simp)
      _ (fun x _ hx ↦ Finsupp.single_eq_of_ne' (by simpa using hx))]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  obtain rfl : f x = y := by simpa using hx
  simp

lemma toStdSimplexSet_symm_map {M N : Type*} [Fintype M] [Fintype N] (f : M → N)
    (x : _root_.stdSimplex ℝ M) :
    (toStdSimplexSet N).symm (_root_.stdSimplex.map f x) =
      map f ((toStdSimplexSet M).symm x) := by
  rw [Homeomorph.symm_apply_eq, toStdSimplexSet_map, Homeomorph.apply_symm_apply]

lemma toStdSimplexSet_single {M : Type*} [Fintype M] [DecidableEq M] (m : M) :
    toStdSimplexSet M (single m) = _root_.stdSimplex.vertex m := by
  ext i
  simp [single, Pi.single_apply, Finsupp.single_apply, eq_comm]

lemma toStdSimplexSet_symm_vertex {M : Type*} [Fintype M] [DecidableEq M] (m : M) :
    (toStdSimplexSet M).symm (_root_.stdSimplex.vertex m) = single m := by
  rw [Homeomorph.symm_apply_eq, toStdSimplexSet_single]

lemma stdSimplexHomeomorphUnitInterval_toStdSimplexSet (w : StdSimplex ℝ (Fin 2)) :
    stdSimplexHomeomorphUnitInterval (toStdSimplexSet _ w) = homeomorphI w := (rfl)

lemma homeomorphI_toStdSimplexSet_symm (x : _root_.stdSimplex ℝ (Fin 2)) :
    homeomorphI ((toStdSimplexSet _).symm x) = stdSimplexHomeomorphUnitInterval x := (rfl)

end Convexity.StdSimplex

namespace SimplexCategory

/-- Mathlib's topological simplex, in the set model of the standard simplex. -/
def toTopSet (n : SimplexCategory) :
    toTop.{u}.obj n ≃ₜ _root_.stdSimplex ℝ (Fin (n.len + 1)) :=
  Homeomorph.ulift.trans (StdSimplex.toStdSimplexSet _)

lemma toTopSet_apply (n : SimplexCategory) (x : toTop.{u}.obj n) :
    toTopSet n x = StdSimplex.toStdSimplexSet _ x.down := rfl

lemma toTopSet_symm_apply_down (n : SimplexCategory)
    (w : _root_.stdSimplex ℝ (Fin (n.len + 1))) :
    ((toTopSet.{u} n).symm w).down = (StdSimplex.toStdSimplexSet _).symm w := rfl

lemma toTopSet_apply_apply (n : SimplexCategory) (x : toTop.{u}.obj n) (i : Fin (n.len + 1)) :
    toTopSet n x i = x.down.weights i := rfl

lemma toTopSet_map {m n : SimplexCategory} (α : m ⟶ n) (x : toTop.{u}.obj m) :
    toTopSet n (toTop.{u}.map α x) = _root_.stdSimplex.map α (toTopSet m x) :=
  StdSimplex.toStdSimplexSet_map α x.down

lemma toTop_map_toTopSet_symm {m n : SimplexCategory} (α : m ⟶ n)
    (w : _root_.stdSimplex ℝ (Fin (m.len + 1))) :
    toTop.{u}.map α ((toTopSet m).symm w) = (toTopSet n).symm (_root_.stdSimplex.map α w) := by
  rw [Homeomorph.eq_symm_apply, toTopSet_map, Homeomorph.apply_symm_apply]

lemma toTopSet_symm_vertex (n : SimplexCategory) (i : Fin (n.len + 1)) :
    ((toTopSet.{u} n).symm (_root_.stdSimplex.vertex i)).down = StdSimplex.single i :=
  StdSimplex.toStdSimplexSet_symm_vertex i

lemma toTopSet_up_single (n : SimplexCategory) (i : Fin (n.len + 1)) :
    toTopSet.{u} n (ULift.up (StdSimplex.single i)) = _root_.stdSimplex.vertex i :=
  StdSimplex.toStdSimplexSet_single i

open SSet in
/-- The homeomorphism between the topological realization of a standard simplex in `SSet` and
the set model of the topological standard simplex. -/
def toTopHomeoSet (n : SimplexCategory) :
    |stdSimplex.{u}.obj n| ≃ₜ _root_.stdSimplex ℝ (Fin (n.len + 1)) :=
  n.toTopHomeo.trans (StdSimplex.toStdSimplexSet _)

lemma toTopHomeoSet_apply (n : SimplexCategory) (x : |SSet.stdSimplex.{u}.obj n|) :
    n.toTopHomeoSet x = StdSimplex.toStdSimplexSet _ (n.toTopHomeo x) := rfl

lemma toTopHomeoSet_symm_apply (n : SimplexCategory)
    (w : _root_.stdSimplex ℝ (Fin (n.len + 1))) :
    n.toTopHomeoSet.{u}.symm w = n.toTopHomeo.symm ((StdSimplex.toStdSimplexSet _).symm w) := rfl

lemma toTopHomeoSet_naturality_apply {n m : SimplexCategory} (f : n ⟶ m)
    (x : |SSet.stdSimplex.obj n|) :
    m.toTopHomeoSet ((SSet.toTop.{u}.map (SSet.stdSimplex.map f) x)) =
      (_root_.stdSimplex.map f) (n.toTopHomeoSet x) := by
  rw [toTopHomeoSet_apply, toTopHomeo_naturality_apply, StdSimplex.toStdSimplexSet_map]
  rfl

lemma toTopHomeoSet_naturality {n m : SimplexCategory} (f : n ⟶ m) :
    toTopHomeoSet m ∘ SSet.toTop.{u}.map (SSet.stdSimplex.map f) =
      _root_.stdSimplex.map f ∘ n.toTopHomeoSet :=
  funext (toTopHomeoSet_naturality_apply f)

lemma toTopHomeoSet_symm_naturality_apply {n m : SimplexCategory} (f : n ⟶ m)
    (x : _root_.stdSimplex ℝ (Fin (n.len + 1))) :
    m.toTopHomeoSet.symm (_root_.stdSimplex.map f x) =
      SSet.toTop.{u}.map (SSet.stdSimplex.map f) (n.toTopHomeoSet.symm x) := by
  rw [Homeomorph.symm_apply_eq, toTopHomeoSet_naturality_apply, Homeomorph.apply_symm_apply]

lemma toTopHomeoSet_symm_naturality {n m : SimplexCategory} (f : n ⟶ m) :
    m.toTopHomeoSet.symm ∘ _root_.stdSimplex.map f =
      (SSet.toTop.{u}.map (SSet.stdSimplex.map f)).hom ∘ n.toTopHomeoSet.symm :=
  funext (toTopHomeoSet_symm_naturality_apply f)

end SimplexCategory

namespace TopCat

/-- The singular simplices of a space, as continuous maps out of the set model of the standard
simplex. -/
def toSSetObjEquivSet (X : TopCat.{u}) (n : SimplexCategoryᵒᵖ) :
    (toSSet.obj X).obj n ≃ C(_root_.stdSimplex ℝ (Fin (n.unop.len + 1)), X) :=
  (X.toSSetObjEquiv n).trans
    ((StdSimplex.toStdSimplexSet _).continuousMapCongr (.refl _))

lemma toSSetObjEquivSet_apply (X : TopCat.{u}) (n : SimplexCategoryᵒᵖ)
    (σ : (toSSet.obj X).obj n) (w : _root_.stdSimplex ℝ (Fin (n.unop.len + 1))) :
    X.toSSetObjEquivSet n σ w =
      ConcreteCategory.hom σ.down ((SimplexCategory.toTopSet n.unop).symm w) := rfl

lemma toSSetObjEquivSet_symm_apply_down (X : TopCat.{u}) (n : SimplexCategoryᵒᵖ)
    (g : C(_root_.stdSimplex ℝ (Fin (n.unop.len + 1)), X))
    (x : SimplexCategory.toTop.{u}.obj n.unop) :
    ConcreteCategory.hom ((X.toSSetObjEquivSet n).symm g).down x =
      g (SimplexCategory.toTopSet n.unop x) := rfl

lemma toSSetObjEquivSet_apply_eq (X : TopCat.{u}) (n : SimplexCategoryᵒᵖ)
    (σ : (toSSet.obj X).obj n) (w : _root_.stdSimplex ℝ (Fin (n.unop.len + 1))) :
    X.toSSetObjEquivSet n σ w = X.toSSetObjEquiv n σ ((StdSimplex.toStdSimplexSet _).symm w) :=
  rfl

lemma toSSetObjEquiv_apply_eq (X : TopCat.{u}) (n : SimplexCategoryᵒᵖ)
    (σ : (toSSet.obj X).obj n) (z : StdSimplex ℝ (Fin (n.unop.len + 1))) :
    X.toSSetObjEquiv n σ z = X.toSSetObjEquivSet n σ (StdSimplex.toStdSimplexSet _ z) := by
  rw [toSSetObjEquivSet_apply_eq, Homeomorph.symm_apply_apply]

lemma coe_toSSetObjEquivSet (X : TopCat.{u}) (n : SimplexCategoryᵒᵖ) (σ : (toSSet.obj X).obj n) :
    ⇑(X.toSSetObjEquivSet n σ) = X.toSSetObjEquiv n σ ∘ (StdSimplex.toStdSimplexSet _).symm := rfl

lemma range_toSSetObjEquivSet (X : TopCat.{u}) (n : SimplexCategoryᵒᵖ) (σ : (toSSet.obj X).obj n) :
    Set.range (X.toSSetObjEquivSet n σ) = Set.range (X.toSSetObjEquiv n σ) := by
  rw [coe_toSSetObjEquivSet, (StdSimplex.toStdSimplexSet _).symm.surjective.range_comp]

@[simp]
lemma toSSetObjEquivSet_naturality_apply {X : TopCat.{u}} {n m : SimplexCategory} (f : n ⟶ m)
    (x : (toSSet.obj X).obj (op m)) (z : _root_.stdSimplex ℝ (Fin (n.len + 1))) :
    X.toSSetObjEquivSet _ ((toSSet.obj X).map f.op x) z =
      X.toSSetObjEquivSet _ x (_root_.stdSimplex.map f z) := by
  rw [toSSetObjEquivSet_apply, toSSetObjEquivSet_apply]
  change ConcreteCategory.hom x.down (SimplexCategory.toTop.map f _) = _
  rw [SimplexCategory.toTop_map_toTopSet_symm]

lemma toSSetObjEquivSet_symm_naturality {X : TopCat.{u}} {n m : SimplexCategory} (f : n ⟶ m)
    (g : C(_root_.stdSimplex ℝ (Fin (m.len + 1)), X)) :
    (toSSet.obj X).map f.op ((X.toSSetObjEquivSet _).symm g) =
      (X.toSSetObjEquivSet _).symm
        (g.comp ⟨_root_.stdSimplex.map f, _root_.stdSimplex.continuous_map f⟩) := by
  apply (X.toSSetObjEquivSet _).injective
  ext z
  rw [toSSetObjEquivSet_naturality_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  rfl

@[simp]
lemma toSSetObjEquivSet_toSSet_map {X Y : TopCat.{u}} (f : X ⟶ Y) {n : SimplexCategoryᵒᵖ}
    (σ : (toSSet.obj X).obj n) :
    Y.toSSetObjEquivSet n ((toSSet.map f).app n σ) = f.hom.comp (X.toSSetObjEquivSet n σ) := rfl

@[simp]
lemma toSSetObjEquivSet_δ_apply {X : TopCat.{u}} {n : ℕ}
    (x : toSSet.obj X _⦋n + 1⦌) (i : Fin (n + 2)) (z : _root_.stdSimplex ℝ (Fin (n + 1))) :
    X.toSSetObjEquivSet _ ((toSSet.obj X).δ i x) z =
      X.toSSetObjEquivSet _ x (_root_.stdSimplex.map i.succAbove z) :=
  toSSetObjEquivSet_naturality_apply (SimplexCategory.δ i) x z

@[simp]
lemma toSSetObjEquivSet_σ_apply {X : TopCat.{u}} {n : ℕ}
    (x : toSSet.obj X _⦋n⦌) (i : Fin (n + 1)) (z : _root_.stdSimplex ℝ (Fin (n + 2))) :
    X.toSSetObjEquivSet _ ((toSSet.obj X).σ i x) z =
      X.toSSetObjEquivSet _ x (_root_.stdSimplex.map i.predAbove z) :=
  toSSetObjEquivSet_naturality_apply (SimplexCategory.σ i) x z

lemma toSSetObj₀Equiv_eq_toSSetObjEquivSet {X : TopCat.{u}} (x : toSSet.obj X _⦋0⦌)
    (w : _root_.stdSimplex ℝ (Fin (⦋0⦌.len + 1))) :
    toSSetObj₀Equiv x = X.toSSetObjEquivSet _ x w := by
  rw [toSSetObj₀Equiv_apply, toSSetObjEquivSet_apply_eq]
  exact congrArg _ (Subsingleton.elim _ _)

lemma toSSetObj₀Equiv_apply_set {X : TopCat.{u}} (x : toSSet.obj X _⦋0⦌) :
    toSSetObj₀Equiv x = X.toSSetObjEquivSet _ x default :=
  toSSetObj₀Equiv_eq_toSSetObjEquivSet x default

lemma toSSetObj₀Equiv_symm_apply_set {X : TopCat.{u}} (x : X) :
    toSSetObj₀Equiv.symm x = (X.toSSetObjEquivSet _).symm (ContinuousMap.const _ x) := (rfl)

lemma stdSimplexHomeomorphI_apply_set (w : StdSimplex ℝ (Fin 2)) :
    stdSimplexHomeomorphI.{u} w =
      ULift.up (stdSimplexHomeomorphUnitInterval (StdSimplex.toStdSimplexSet _ w)) := (rfl)

end TopCat

lemma SSet.stdSimplex.toTopObjIsoI_hom_apply_set (x : |(Δ[1] : SSet.{u})|) :
    toTopObjIsoI.{u}.hom x =
      ULift.up (stdSimplexHomeomorphUnitInterval (SimplexCategory.toTopHomeoSet ⦋1⦌ x)) := (rfl)
