module

public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.StdSimplexSetModel
import Aesop.Main
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

@[expose] public section

/-!
# Three models of the topological simplices

This file concerns three fixed constructions of the cosimplicial topological simplex:

* the **legacy** model `o` (Mathlib `6c193806`, used by J. Riou's `topcat-model-category`
  `6c0c356`): coordinate simplex `stdSimplex ℝ (Fin (n+1)) ⊆ Fin (n+1) → ℝ`, operator
  `stdSimplex.map` (restriction of `FunOnFinite.linearMap`);
* the **baseline** model `b`: Mathlib's own
  `SimplexCategory.toTop₀`, the same coordinate construction;
* the **finite-weight** model `w` (Mathlib `2cabef97`, used by Tau Ceti `da4d8dc`): the structure
  `Convexity.StdSimplex ℝ (Fin (n+1))` of finitely supported weights, operator
  `Convexity.StdSimplex.map` (`Finsupp.mapDomain` on weights).

The legacy definitions are adapted from Mathlib at that revision, in the namespace
`StableAdams.GammaSpaceHomotopyTheory.Models.CoordinateSimplex`; the finite-weight statement is in
`StableAdams.GammaSpaceHomotopyTheory.Models.Weight`. Statements concern the explicitly
described models.

Main results:
* `CoordinateSimplex.toTop₀_map_coe`, `baseline_toTop₀_map_coe`: the operator is the restriction of
  `FunOnFinite.linearMap`, with coordinate formula `coord_formula`;
* `Weight.weights_map`: the finite-weight operator has weights `Finsupp.mapDomain u t`;
* `CoordinateSimplex.toTop_eq`, `baseline_toTop_eq`: the universe-lifted functors are the `toTop₀`
  functors composed with `TopCat.uliftFunctor`;
* `CoordinateSimplex.toTop₀IsoBaseline`, `CoordinateSimplex.toTopIsoBaseline`: the legacy model is
  isomorphic to the baseline one.
-/

open CategoryTheory Convexity

open scoped Simplicial

universe u

namespace StableAdams.GammaSpaceHomotopyTheory.Models

/-! ### The legacy (coordinate) model -/

namespace CoordinateSimplex

attribute [local simp] stdSimplex.map_comp_apply in
/-- Adapted from `SimplexCategory.toTop₀` (Mathlib `6c193806`,
`Mathlib/AlgebraicTopology/TopologicalSimplex.lean`): the coordinate topological simplices. -/
@[simps obj map]
noncomputable def toTop₀ : CosimplicialObject TopCat.{0} where
  obj n := TopCat.of (stdSimplex ℝ (Fin (n.len + 1)))
  map f := TopCat.ofHom ⟨_, stdSimplex.continuous_map f⟩

/-- Adapted from `SimplexCategory.toTop` (Mathlib `6c193806`,
`Mathlib/AlgebraicTopology/TopologicalSimplex.lean`). -/
noncomputable def toTop : SimplexCategory ⥤ TopCat.{u} :=
  toTop₀ ⋙ TopCat.uliftFunctor.{u, 0}

lemma toTop_eq : toTop.{u} = toTop₀ ⋙ TopCat.uliftFunctor.{u, 0} := rfl

/-- The legacy model is isomorphic to the baseline definition, by the coordinate-preserving
homeomorphism `Convexity.StdSimplex.toStdSimplexSet`. -/
noncomputable def toTop₀IsoBaseline : toTop₀ ≅ SimplexCategory.toTop₀ :=
  NatIso.ofComponents
    (fun n => TopCat.isoOfHomeo (StdSimplex.toStdSimplexSet (Fin (n.len + 1))).symm)
    (fun f => by
      ext t
      exact StdSimplex.toStdSimplexSet_symm_map f t)

noncomputable def toTopIsoBaseline : toTop.{u} ≅ SimplexCategory.toTop.{u} :=
  Functor.isoWhiskerRight toTop₀IsoBaseline TopCat.uliftFunctor.{u, 0}

/-- **Legacy operator**: the action of `toTop₀` on `u` is the restriction of
`FunOnFinite.linearMap ℝ ℝ u`. -/
lemma toTop₀_map_coe {m n : SimplexCategory} (f : m ⟶ n) (t : stdSimplex ℝ (Fin (m.len + 1))) :
    ((show stdSimplex ℝ (Fin (n.len + 1)) from toTop₀.map f t) : Fin (n.len + 1) → ℝ) =
      FunOnFinite.linearMap ℝ ℝ f (t : Fin (m.len + 1) → ℝ) := rfl

end CoordinateSimplex

/-- **Baseline operator**: the action of `SimplexCategory.toTop₀` is the
restriction of `FunOnFinite.linearMap`. -/
lemma baseline_toTop₀_map_coe {m n : SimplexCategory} (f : m ⟶ n)
    (t : stdSimplex ℝ (Fin (m.len + 1))) :
    (StdSimplex.toStdSimplexSet (Fin (n.len + 1))
        (SimplexCategory.toTop₀.map f ((StdSimplex.toStdSimplexSet (Fin (m.len + 1))).symm t)) :
      Fin (n.len + 1) → ℝ) =
      FunOnFinite.linearMap ℝ ℝ f (t : Fin (m.len + 1) → ℝ) :=
  congrArg Subtype.val ((StdSimplex.toStdSimplexSet_map f _).trans
    (congrArg _ (Homeomorph.apply_symm_apply _ t)))

lemma baseline_toTop_eq : SimplexCategory.toTop.{u} =
    SimplexCategory.toTop₀ ⋙ TopCat.uliftFunctor.{u, 0} := rfl

/-- The coordinate formula `(u_* t)_j = ∑_{u i = j} t_i` for the coordinate operator. -/
lemma coord_formula {I J : Type*} [Fintype I] [Fintype J] [DecidableEq J] (u : I → J)
    (t : stdSimplex ℝ I) (j : J) :
    (stdSimplex.map u t : J → ℝ) j = ∑ i with u i = j, (t : I → ℝ) i := by
  rw [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply]

/-- The coordinate operator `stdSimplex.map u` is the restriction of `FunOnFinite.linearMap`. -/
lemma coord_map_coe {I J : Type*} [Fintype I] [Fintype J] (u : I → J) (t : stdSimplex ℝ I) :
    (stdSimplex.map u t : J → ℝ) = FunOnFinite.linearMap ℝ ℝ u (t : I → ℝ) := rfl

/-! ### The finite-weight model -/

namespace Weight

/-- The finite-weight operator has weights `Finsupp.mapDomain u t`
(`Convexity.StdSimplex.map`, Mathlib `2cabef97`, `Mathlib/Geometry/Convex/ConvexSpace/Defs.lean`). -/
lemma weights_map {I J : Type*} (u : I → J) (t : StdSimplex ℝ I) :
    (StdSimplex.map u t).weights = Finsupp.mapDomain u t.weights := rfl

end Weight

end StableAdams.GammaSpaceHomotopyTheory.Models
