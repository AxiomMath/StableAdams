module

public import Mathlib.Algebra.Group.End
public import Mathlib.AlgebraicTopology.SimplicialSet.StdSimplex
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.Tactic.Lemma
public import StableAdams.AlgebraicTopology.Quasicategory.MappingSpace.LeftKanComplex
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Degenerate edges under the Yoneda equivalence

Two identities for `SSet.yonedaEquiv`: for `g : Δ[0] ⟶ X`, the map `σ 0 ≫ g : Δ[1] ⟶ X`
corresponds to the degenerate edge on the vertex of `g` (`ye_σ0`), and for `e : Δ[1] ⟶ X` the map
`σ 0 ≫ δ k ≫ e` corresponds to the degenerate edge on the `k`-th face of the edge of `e`
(`ye_δσ0`).
-/

open CategoryTheory Limits Simplicial Opposite

universe u

noncomputable section

namespace StableAdams.PicardFundamentalGroup

open SSet StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.QCat

variable {E : SSet.{u}} [E.Quasicategory] {C : Type u} [SmallCategory C] (p : E ⟶ nerve C)
  [InnerFibration p]

lemma ye_σ0 {X : SSet.{u}} (g : (Δ[0] : SSet.{u}) ⟶ X) :
    SSet.yonedaEquiv (stdSimplex.σ 0 ≫ g) = X.σ 0 (SSet.yonedaEquiv g) :=
  (SSet.yonedaEquiv_naturality (SimplexCategory.σ 0) g).symm

lemma ye_δσ0 {X : SSet.{u}} (k : Fin 2) (e : (Δ[1] : SSet.{u}) ⟶ X) :
    SSet.yonedaEquiv (stdSimplex.σ 0 ≫ stdSimplex.δ k ≫ e) = X.σ 0 (X.δ k (SSet.yonedaEquiv e)) := by
  rw [ye_σ0, ← Core.face_of_map]

end StableAdams.PicardFundamentalGroup
