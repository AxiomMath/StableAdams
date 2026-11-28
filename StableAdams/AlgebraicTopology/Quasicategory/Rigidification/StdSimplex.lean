module

public import StableAdams.AlgebraicTopology.Quasicategory.Rigidification.FunctorExtension
import Mathlib.Algebra.Order.Algebra
import Mathlib.Geometry.Convex.ConvexSpace.Defs
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.Quasicategory.Rigidification.Adjunction

@[expose] public section

/-!
# `𝔖 Δ[n] ≅ T[n]`

The rigidification of the standard simplex is the inclusion-ordered thickening
`T[n] = SimplicialThickening (ULift (Fin (n + 1)))` (the universe-lifted Mathlib thickening of
`Fin (n + 1)` used by `N_hc`): the comparison `T[n] → 𝔖 Δ[n]` is the simplex functor `ι` of the
top simplex, the inverse is the extension of the Yoneda map `Δ[n] → N_hc T[n]` of `𝟙 T[n]`.

Also: the object set of `𝔖 K` is `K₀` (so `𝔖 ∅` has no objects).
-/

open CategoryTheory MonoidalCategory Simplicial Opposite

namespace StableAdams.GammaSpaceHomotopyTheory.RigidificationAdjunction

universe u

open StableAdams.SectionedFibrationClassification.Binerve (T hcNerve)
open StableAdams.SectionedFibrationClassification.DiscreteHc (hcMap)

variable (n : ℕ)

/-- The top simplex of `Δ[n]`. -/
abbrev topS : (Δ[n] : SSet.{u}) _⦋n⦌ := SSet.yonedaEquiv (𝟙 _)

/-- The Yoneda map `Δ[n] → N_hc T[n]` of the identity functor of `T[n]`. -/
def toT : (Δ[n] : SSet.{u}) ⟶ hcNerve.{u, u} (T.{u} n) :=
  SSet.yonedaEquiv.symm (EnrichedFunctor.id SSet.{u} (T.{u} n))

/-- `T[n] → 𝔖 Δ[n]`: the simplex functor of the top simplex. -/
def toRig : EnrichedFunctor SSet.{u} (T.{u} n) (Rig (Δ[n] : SSet.{u})) := iota (topS n)

/-- `𝔖 Δ[n] → T[n]`: the extension of `toT`. -/
def fromRig : EnrichedFunctor SSet.{u} (Rig (Δ[n] : SSet.{u})) (T.{u} n) := ext (toT n)

lemma yonedaEquiv_toT : SSet.yonedaEquiv (toT.{u} n) = EnrichedFunctor.id SSet.{u} (T.{u} n) :=
  Equiv.apply_symm_apply _ _

lemma toT_comp_hcMap : toT.{u} n ≫ hcMap (toRig n) = eta (Δ[n] : SSet.{u}) := by
  apply SSet.yonedaEquiv.injective
  change (hcMap (toRig.{u} n)).app _ (SSet.yonedaEquiv (toT.{u} n)) = (eta _).app _ (topS n)
  rw [yonedaEquiv_toT]
  rfl

theorem fromRig_comp_toRig :
    (fromRig.{u} n).comp SSet.{u} (toRig n) = EnrichedFunctor.id SSet.{u} (Rig (Δ[n] : SSet.{u})) :=
  eq_of_eta_comp (by
    rw [hcMap_comp, ← Category.assoc, fromRig, eta_comp_hcMap_ext, toT_comp_hcMap, hcMap_id,
      Category.comp_id])

/-- On objects, `𝔖 Δ[n] → T[n]` sends the vertex `i` to `i`. -/
lemma fromRig_obj (i : Fin (n + 1)) :
    (fromRig.{u} n).obj ⟨SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⦋0⦌ ⦋n⦌ i)⟩ =
      SimplicialThickening.mk (ULift.up i) := rfl

end StableAdams.GammaSpaceHomotopyTheory.RigidificationAdjunction
