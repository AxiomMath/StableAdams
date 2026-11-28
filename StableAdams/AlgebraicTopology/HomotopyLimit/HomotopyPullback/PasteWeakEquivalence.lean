module

public import StableAdams.AlgebraicTopology.HomotopyLimit.HomotopyPullback.Basic
import Mathlib.CategoryTheory.Adhesive.Basic
import Mathlib.CategoryTheory.Limits.Shapes.Countable
import StableAdams.AlgebraicTopology.HomotopyLimit.HomotopyPullback.DerivedFiber
import StableAdams.AlgebraicTopology.HomotopyLimit.HomotopyPullback.SimplicialSet
import StableAdams.AlgebraicTopology.HomotopyLimit.HomotopyPullback.FiberwiseHomotopy
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Pasting a homotopy cartesian square with a square of weak horizontal maps

* **`hc_paste_weak`**: if the left square `v₀ ≫ g₀ = f₀ ≫ v₁` is homotopy cartesian and the right square
  `v₁ ≫ g₁ = f₁ ≫ v₂` has weak equivalences `f₁`, `g₁` as its horizontal maps, the composite square is homotopy
  cartesian (the right square is homotopy cartesian by `hc_of_weq_sides`, then horizontal pasting).

This is the step "the forgetful square `w` from enriched to original forward universal diagrams has weak total and
zero-section base maps at every rigid value, so it is homotopy cartesian; pasting makes the composite `J = w J^±`
square homotopy cartesian" of `proof-corrected-bar-evaluation-and-forgetful-naturality`; no inverse to `w` is chosen.
-/

open CategoryTheory StableAdams.GammaSpaceHomotopyTheory.ProperModelDerivedPullback

universe u

namespace StableAdams.SectionedFibrationClassification.CBar

attribute [local instance] StableAdams.GammaSpaceHomotopyTheory.KanQuillen.modelCategory

/-- **A strict square with weak horizontal maps is homotopy cartesian** (universe-polymorphic form of the argument of
`FracQ.isHC_of_weq_sides`). -/
theorem hc_of_weq_sides {A B D P : SSet.{u}} (a : A ⟶ D) (b : B ⟶ D) (pa : P ⟶ A) (pb : P ⟶ B)
    (w : pa ≫ a = pb ≫ b) (ha : StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence a) (hpb : StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence pb) :
    IsHomotopyCartesian sSetFact a b pa pb w := by
  have w' : b ≫ 𝟙 D = 𝟙 B ≫ b := by simp
  refine (StableAdams.GammaSpaceHomotopyTheory.PointedSimplicialSetModel.sSet_isHomotopyCartesian_iff_of_weakEquivalence a b pa pb w (𝟙 D) b b (𝟙 B) w'
    a (𝟙 _) (𝟙 _) pb (by simp) (by simp) (by simp [w]) (by simp) ha (StableAdams.GammaSpaceHomotopyTheory.SSetW.isWeakEquivalence_id _)
    (StableAdams.GammaSpaceHomotopyTheory.SSetW.isWeakEquivalence_id _) hpb).2 ?_
  refine (StableAdams.SectionedFibrationClassification.FracQ.isHC_iff_weq _ _ _ _ _).2 ?_
  refine StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence.of_comp_left
    (StableAdams.GammaSpaceHomotopyTheory.SSetW.isWeakEquivalence_of_isIso (Limits.pullback.snd (𝟙 D) (fibRepP sSetFact b))) ?_
  rw [comparison_snd, Category.id_comp]
  exact StableAdams.GammaSpaceHomotopyTheory.PuncturedCellRetraction.isWeakEquivalence_fibRepI b

/-- **An HC square pasted with a square of weak horizontal maps is HC.** -/
theorem hc_paste_weak {X₀ X₁ X₂ Y₀ Y₁ Y₂ : SSet.{u}} (f₀ : X₀ ⟶ X₁) (f₁ : X₁ ⟶ X₂) (g₀ : Y₀ ⟶ Y₁)
    (g₁ : Y₁ ⟶ Y₂) (v₀ : X₀ ⟶ Y₀) (v₁ : X₁ ⟶ Y₁) (v₂ : X₂ ⟶ Y₂) (wl : v₀ ≫ g₀ = f₀ ≫ v₁)
    (wr : v₁ ≫ g₁ = f₁ ≫ v₂) (hl : IsHomotopyCartesian sSetFact g₀ v₁ v₀ f₀ wl)
    (hf : StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence f₁) (hg : StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence g₁) :
    IsHomotopyCartesian sSetFact (g₀ ≫ g₁) v₂ v₀ (f₀ ≫ f₁)
      (by rw [← Category.assoc, wl, Category.assoc, wr, Category.assoc]) :=
  StableAdams.GammaSpaceHomotopyTheory.PointedSimplicialSetModel.sSet_isHomotopyCartesian_paste f₀ f₁ g₀ g₁ v₀ v₁ v₂ wl wr hl
    (hc_of_weq_sides g₁ v₂ v₁ f₁ wr hg hf)

end StableAdams.SectionedFibrationClassification.CBar
