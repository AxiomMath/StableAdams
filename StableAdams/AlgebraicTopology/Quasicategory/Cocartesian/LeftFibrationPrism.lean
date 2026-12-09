module

public import Mathlib.Algebra.Group.End
public import Mathlib.AlgebraicTopology.SimplicialSet.Horn
public import Mathlib.Combinatorics.Quiver.ReflQuiver
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.Quasicategory.MappingSpace.LeftKanComplex
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Lifting `Λ[2, 1]`-horns over a base filler

`lift₂₁`: for `π : X ⟶ Y` with the lifting property against `Λ[2, 1] ⟶ Δ[2]`, two composable edges
`a`, `c` of `X` and a `2`-simplex `b` of `Y` with `d₂ b = π a` and `d₀ b = π c`, there is a
`2`-simplex `σ` of `X` over `b` with `d₂ σ = a` and `d₀ σ = c`. The lemmas `mm`, `ye_δ` and
`ye_comp_app` are identities for the simplicial structure maps and `SSet.yonedaEquiv`.
-/

open CategoryTheory Limits Simplicial Opposite

universe u

noncomputable section

namespace StableAdams.PicardFundamentalGroup

open SSet StableAdams.SectionedFibrationClassification

/-- Lift of a `Λ[2,1]` horn with a base filler. -/
lemma lift₂₁ {X Y : SSet.{u}} (π : X ⟶ Y) [HasLiftingProperty Λ[2, 1].ι π] (a c : Δ[1] ⟶ X)
    (w : stdSimplex.δ 0 ≫ a = stdSimplex.δ 1 ≫ c) (b : Δ[2] ⟶ Y)
    (ha : stdSimplex.δ 2 ≫ b = a ≫ π) (hc : stdSimplex.δ 0 ≫ b = c ≫ π) :
    ∃ σ : Δ[2] ⟶ X, stdSimplex.δ 2 ≫ σ = a ∧ stdSimplex.δ 0 ≫ σ = c ∧ σ ≫ π = b := by
  have sq : CommSq (horn₂₁.isPushout.{u}.desc a c w) Λ[2, 1].ι π b := ⟨by
    apply horn₂₁.isPushout.{u}.hom_ext
    · rw [horn₂₁.isPushout.inl_desc_assoc, ← Category.assoc, horn.ι_ι, ha]
    · rw [horn₂₁.isPushout.inr_desc_assoc, ← Category.assoc, horn.ι_ι, hc]⟩
  refine ⟨sq.lift, ?_, ?_, sq.fac_right⟩
  · rw [← horn.ι_ι 1 2 (by simp), Category.assoc, sq.fac_left]
    exact horn₂₁.isPushout.inl_desc _ _ _
  · rw [← horn.ι_ι 1 0 (by simp), Category.assoc, sq.fac_left]
    exact horn₂₁.isPushout.inr_desc _ _ _

lemma mm {Y : SSet.{u}} {m n k : ℕ} (a : Y _⦋k⦌) (f : ⦋m⦌ ⟶ ⦋n⦌) (g : ⦋n⦌ ⟶ ⦋k⦌) :
    Y.map f.op (Y.map g.op a) = Y.map (f ≫ g).op a := by
  rw [op_comp, Functor.map_comp_apply]

lemma ye_δ {Y : SSet.{u}} {n : ℕ} (j : Fin (n + 2)) (a : Y _⦋n + 1⦌) :
    SSet.yonedaEquiv (stdSimplex.δ j ≫ SSet.yonedaEquiv.symm a) =
      Y.map (SimplexCategory.δ j).op a := by
  rw [← Core.face_of_map, Equiv.apply_symm_apply]
  rfl

lemma ye_comp_app {X Y : SSet.{u}} {n : ℕ} (f : Δ[n] ⟶ X) (π : X ⟶ Y) :
    SSet.yonedaEquiv (f ≫ π) = π.app _ (SSet.yonedaEquiv f) := SSet.yonedaEquiv_comp _ _

end StableAdams.PicardFundamentalGroup
