module

public import StableAdams.AlgebraicTopology.Quasicategory.Cocartesian.Fibration
public import StableAdams.AlgebraicTopology.Quasicategory.LeftFibration.Reversal
import Mathlib.Algebra.Order.Algebra
import Mathlib.CategoryTheory.ExtremalEpi
import Mathlib.Geometry.Convex.ConvexSpace.Defs
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.Quasicategory.Cocartesian.HornCriterion
import StableAdams.AlgebraicTopology.SimplicialSet.AnodyneExtensions.EndpointCylinder

@[expose] public section

/-!
# Left fibrations are coCartesian fibrations with all edges coCartesian

A left fibration lifts every left horn `Λ^i[n] ↪ Δ[n]` (`n ≥ 1`, `0 ≤ i < n`): this includes all
inner horns (so it is inner), the one-vertex horn `Λ^0[1]` (so every base edge lifts from a
prescribed source), and every `Λ^0[n]`, `n ≥ 2` (so every edge is coCartesian by the prefix-slice
horn criterion).
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits MorphismProperty

namespace StableAdams.SectionedFibrationClassification

namespace CoCart

universe u

open SSet PrefixSlice

variable {E S : SSet.{u}} (p : E ⟶ S)

lemma leftFib_hasLiftingProperty (hp : leftFibrations p) {n : ℕ} (i : Fin (n + 2)) (h : i < Fin.last (n + 1)) :
    HasLiftingProperty Λ[n + 1, i].ι p :=
  hp _ (leftHornInclusions.intro i h)

/-- **Every edge of a left fibration is coCartesian.** -/
theorem leftFibration_isCoCartesian (hp : leftFibrations p) (e : (Δ[1] : SSet.{u}) ⟶ E) : IsCoCartesian p e := by
  rw [isCoCartesian_iff]
  intro N hN a b hab _
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  have := leftFib_hasLiftingProperty p hp (n := n) 0 (by rw [Fin.lt_def]; simp)
  have sq : CommSq a (horn (n + 1) 0).ι p b := ⟨hab⟩
  exact ⟨sq.lift, sq.fac_left, sq.fac_right⟩

/-- **A left fibration is an inner fibration.** -/
lemma leftFibration_inner (hp : leftFibrations p) : InnerFibration p := by
  rw [innerFibration_iff]
  rintro _ _ _ ⟨i, h0, hn⟩
  exact leftFib_hasLiftingProperty p hp i hn

/-- **A left fibration is a coCartesian fibration all of whose edges are coCartesian.** -/
theorem leftFibration_isCoCartesianFibration (hp : leftFibrations p) :
    IsCoCartesianFibration p ∧ ∀ e : (Δ[1] : SSet.{u}) ⟶ E, IsCoCartesian p e := by
  refine ⟨⟨leftFibration_inner p hp, fun e₀ x hx => ?_⟩, leftFibration_isCoCartesian p hp⟩
  have := leftFib_hasLiftingProperty p hp (n := 0) 0 (by decide)
  let iso : (Δ[0] : SSet.{u}) ≅ ((Λ[1, 0] : (Δ[1] : SSet.{u}).Subcomplex) : SSet.{u}) :=
    stdSimplex.faceSingletonIso (0 : Fin 2) ≪≫ Subcomplex.eqToIso horn_one_zero.symm
  have hι : iso.hom ≫ Λ[1, 0].ι = stdSimplex.δ 1 := stdSimplex.faceSingletonIso_zero_hom_comp_ι_eq_δ
  have sq : CommSq (iso.inv ≫ x) Λ[1, 0].ι p e₀ := ⟨by
    rw [← cancel_epi iso.hom, Category.assoc, Iso.hom_inv_id_assoc, ← Category.assoc, hι, hx]⟩
  refine ⟨sq.lift, ?_, sq.fac_right, leftFibration_isCoCartesian p hp _⟩
  rw [← hι, Category.assoc, sq.fac_left, Iso.hom_inv_id_assoc]

end CoCart

end StableAdams.SectionedFibrationClassification
