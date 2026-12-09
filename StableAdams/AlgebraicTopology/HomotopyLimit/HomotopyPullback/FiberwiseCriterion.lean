module

public import StableAdams.AlgebraicTopology.HomotopyLimit.HomotopyPullback.DerivedFiber
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.HomotopyLimit.HomotopyPullback.Product
import StableAdams.AlgebraicTopology.SimplicialSet.SharpMap.Basic
import StableAdams.AlgebraicTopology.HomotopyLimit.HomotopyPullback.RightProper
import StableAdams.AlgebraicTopology.HomotopyLimit.HomotopyPullback.SimplicialSet
import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.TwoOutOfThree
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Homotopy-cartesian squares from fibrewise data

Generic, for simplicial sets (convention `ProperModelDerivedPullback.sSetFact`):

* `hc_point_of_weak`: a square over the identity of `Δ[0]` with weak top map is homotopy
  cartesian;
* `weak_dfm_of_left_outer`: pointwise right cancellation: if the left square and the outer
  rectangle of a ladder are homotopy cartesian, the derived-fibre map of the right square over the
  image of a vertex is weak;
* **`hc_of_fibres`**: a commutative square of simplicial sets is homotopy cartesian as soon as,
  over every vertex `b` of the source base, the fibre squares of both vertical maps are homotopy
  cartesian and the induced map of these fibres is weak.
-/

open CategoryTheory Limits Opposite Simplicial HomotopicalAlgebra

universe u

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.FreeCategoryGroupoidCompletion

open StableAdams.GammaSpaceHomotopyTheory.ProperModelDerivedPullback

attribute [local instance] KanQuillen.modelCategory

/-- The map to the point. -/
abbrev pt (X : SSet.{u}) : X ⟶ Δ[0] := SSet.stdSimplex.isTerminalObj₀.from X

lemma pt_ext {X : SSet.{u}} (f g : X ⟶ Δ[0]) : f = g := SSet.stdSimplex.isTerminalObj₀.hom_ext _ _

/-- **A square over the identity of the point with weak top map is homotopy cartesian.** -/
theorem hc_point_of_weak {P P' : SSet.{u}} (φ : P ⟶ P') (hφ : SSetW.IsWeakEquivalence φ) :
    IsHomotopyCartesian sSetFact (𝟙 (Δ[0] : SSet.{u})) (pt P') (pt P) φ (pt_ext _ _) := by
  have h0 : IsHomotopyCartesian sSetFact (𝟙 (Δ[0] : SSet.{u})) (pt P') (pt P') (𝟙 P')
      (pt_ext _ _) :=
    SignedWordHammockDiagram.Sharp.isHomotopyCartesian_of_isPullback_of_isSharp
      (IsPullback.of_horiz_isIso ⟨pt_ext _ _⟩) (SegalSpectrification.isSharp_toPoint P')
  exact (PointedSimplicialSetModel.sSet_isHomotopyCartesian_iff_of_weakEquivalence _ _ _ _ _ _ _ _ _ _
    (𝟙 _) (𝟙 _) (𝟙 _) φ (by simp) (by simp) (pt_ext _ _) (by simp)
    (SSetW.isWeakEquivalence_id _) (SSetW.isWeakEquivalence_id _)
    (SSetW.isWeakEquivalence_id _) hφ).2 h0

/-- **Pointwise right cancellation.** -/
theorem weak_dfm_of_left_outer {X₀ X₁ X₂ Y₀ Y₁ Y₂ : SSet.{u}}
    (f₀ : X₀ ⟶ X₁) (f₁ : X₁ ⟶ X₂) (g₀ : Y₀ ⟶ Y₁) (g₁ : Y₁ ⟶ Y₂)
    (v₀ : X₀ ⟶ Y₀) (v₁ : X₁ ⟶ Y₁) (v₂ : X₂ ⟶ Y₂)
    (wl : v₀ ≫ g₀ = f₀ ≫ v₁) (wr : v₁ ≫ g₁ = f₁ ≫ v₂)
    (hl : IsHomotopyCartesian sSetFact g₀ v₁ v₀ f₀ wl)
    (ho : IsHomotopyCartesian sSetFact (g₀ ≫ g₁) v₂ v₀ (f₀ ≫ f₁)
      (by rw [← Category.assoc, wl, Category.assoc, wr, Category.assoc]))
    (b₀ : Y₀ _⦋0⦌) :
    SSetW.IsWeakEquivalence (PuncturedCellRetraction.derivedFibreMap v₁ v₂ f₁ g₁ wr (g₀.app _ b₀)) := by
  rw [PuncturedCellRetraction.isHomotopyCartesian_iff_fibres] at hl ho
  have hcomp : PuncturedCellRetraction.derivedFibreMap v₀ v₁ f₀ g₀ wl b₀ ≫
      PuncturedCellRetraction.derivedFibreMap v₁ v₂ f₁ g₁ wr (g₀.app _ b₀) =
      PuncturedCellRetraction.derivedFibreMap v₀ v₂ (f₀ ≫ f₁) (g₀ ≫ g₁)
        (by rw [← Category.assoc, wl, Category.assoc, wr, Category.assoc]) b₀ := by
    unfold PuncturedCellRetraction.derivedFibreMap
    rw [hPullbackMap_comp]
    exact PuncturedCellRetraction.hPullbackMap_congr _ _ _ _ _ _ _ (Category.comp_id _) rfl rfl
  exact SSetW.IsWeakEquivalence.of_comp_right (hl b₀) (hcomp ▸ ho b₀)

/-- The vertex of `Δ[0]`. -/
abbrev v0 : (Δ[0] : SSet.{u}) _⦋0⦌ := SSet.stdSimplex.obj₀Equiv.symm 0

lemma const_app_v0 {B : SSet.{u}} (b : B _⦋0⦌) : (SSet.const b : (Δ[0] : SSet.{u}) ⟶ B).app _ v0 = b := by
  change B.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op b = b
  rw [← SimplexCategory.eq_const_to_zero (𝟙 ⦋0⦌), op_id, CategoryTheory.Functor.map_id_apply]

/-- **Homotopy-cartesian squares from fibrewise data.** -/
theorem hc_of_fibres {X B X' B' : SSet.{u}} (p : X ⟶ B) (p' : X' ⟶ B') (α : X ⟶ X')
    (f : B ⟶ B') (w : p ≫ f = α ≫ p')
    (P : B _⦋0⦌ → SSet.{u}) (i : ∀ b, P b ⟶ X) (wi : ∀ b, pt (P b) ≫ SSet.const b = i b ≫ p)
    (hi : ∀ b, IsHomotopyCartesian sSetFact (SSet.const b) p (pt (P b)) (i b) (wi b))
    (P' : B' _⦋0⦌ → SSet.{u}) (i' : ∀ b, P' b ⟶ X')
    (wi' : ∀ b, pt (P' b) ≫ SSet.const b = i' b ≫ p')
    (hi' : ∀ b, IsHomotopyCartesian sSetFact (SSet.const b) p' (pt (P' b)) (i' b) (wi' b))
    (φ : ∀ b, P b ⟶ P' (f.app _ b)) (hφ : ∀ b, i b ≫ α = φ b ≫ i' (f.app _ b))
    (hw : ∀ b, SSetW.IsWeakEquivalence (φ b)) :
    IsHomotopyCartesian sSetFact f p' p α w := by
  rw [PuncturedCellRetraction.isHomotopyCartesian_iff_fibres]
  intro b
  have ho : IsHomotopyCartesian sSetFact (SSet.const b ≫ f) p' (pt (P b)) (i b ≫ α)
      (by rw [← Category.assoc, wi, Category.assoc, w, Category.assoc]) := by
    have h := PointedSimplicialSetModel.sSet_isHomotopyCartesian_paste (φ b) (i' (f.app _ b)) (𝟙 _)
      (SSet.const (f.app _ b)) (pt _) (pt _) p' (pt_ext _ _) (wi' _) (hc_point_of_weak _ (hw b))
      (hi' _)
    have e1 : 𝟙 (Δ[0] : SSet.{u}) ≫ SSet.const (f.app _ b) = SSet.const b ≫ f := by
      rw [Category.id_comp, SSet.const_comp]
    exact (SegalSpectrification.isHomotopyCartesian_congr _ e1 (hφ b).symm).1 h
  have := weak_dfm_of_left_outer (i b) α (SSet.const b) f (pt _) p p' (wi b) w (hi b) ho v0
  rwa [const_app_v0] at this

end StableAdams.GammaSpaceHomotopyTheory.FreeCategoryGroupoidCompletion
