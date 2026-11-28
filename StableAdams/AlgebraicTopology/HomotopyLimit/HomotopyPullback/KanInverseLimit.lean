module

public import Mathlib.AlgebraicTopology.SimplicialSet.KanComplex
public import Mathlib.CategoryTheory.Sites.LocalSite
public import StableAdams.AlgebraicTopology.ModelCategory.Reedy.SimplicialSet
import StableAdams.AlgebraicTopology.HomotopyLimit.HomotopyPullback.FibrationLeg
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Weak comparison of Kan inverse limits and one-fibration pullbacks

1. Objectwise weak maps between Reedy-fibrant diagrams of simplicial sets indexed by a small inverse
   Reedy category (no nonidentity direct arrows, i.e. every arrow of `W₂` is an identity) induce weak
   maps of their actual limits.
2. Arbitrary products of weak maps between Kan complexes are weak.
3. Objectwise weak maps between towers of Kan complexes with Kan bonding maps induce weak maps of
   inverse limits.
4. A weak map of spans `A → C ← D` of Kan complexes whose right legs are Kan fibrations induces a
   weak map of actual pullbacks; the left legs are arbitrary.

Weak equivalences are `StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence`, Kan fibrations those of
`SSet.modelCategoryQuillen`, Reedy fibrancy that of `StableAdams.SectionedFibrationClassification.Reedy.reedySSetModelCategory`.
-/

open CategoryTheory Limits HomotopicalAlgebra MorphismProperty Opposite

namespace StableAdams.SectionedFibrationClassification

universe u

open SSet SSet.modelCategoryQuillen Reedy

/-- **Weak comparison of Kan inverse limits and one-fibration pullbacks.** -/
theorem kan_inverse_limits_and_fibrant_pullback_comparison :
    (∀ {R : Type u} [SmallCategory R] {W₁ W₂ : MorphismProperty R} [W₁.IsMultiplicative]
      [W₂.IsMultiplicative] (r : ReedyStructure W₁ W₂ ℕ),
      (∀ ⦃a b : R⦄ (g : a ⟶ b), W₂ g → MorphismProperty.identities R g) →
      ∀ {F G : R ⥤ SSet.{u}} [IsFibrant (C := ReedyDiagram r SSet.{u}) F]
        [IsFibrant (C := ReedyDiagram r SSet.{u}) G] (f : F ⟶ G),
        (∀ x : R, StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence (f.app x)) →
        StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence (limMap f)) ∧
    (∀ {I : Type u} {X Y : I → SSet.{u}} [∀ i, KanComplex (X i)] [∀ i, KanComplex (Y i)]
      (f : ∀ i, X i ⟶ Y i), (∀ i, StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence (f i)) →
        StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence (Limits.Pi.map f)) ∧
    (∀ {X Y : ℕᵒᵖ ⥤ SSet.{u}}, (∀ n, KanComplex (X.obj n)) → (∀ n, KanComplex (Y.obj n)) →
      (∀ n : ℕ, Fibration (X.map (homOfLE (Nat.le_succ n)).op)) →
      (∀ n : ℕ, Fibration (Y.map (homOfLE (Nat.le_succ n)).op)) →
      ∀ (f : X ⟶ Y), (∀ n, StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence (f.app n)) →
        StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence (limMap f)) ∧
    (∀ {A C D A' C' D' : SSet.{u}} [KanComplex A] [KanComplex C] [KanComplex D]
      [KanComplex A'] [KanComplex C'] [KanComplex D']
      (l : A ⟶ C) (k : D ⟶ C) [Fibration k] (l' : A' ⟶ C') (k' : D' ⟶ C') [Fibration k']
      (a : A ⟶ A') (c : C ⟶ C') (d : D ⟶ D') (w₁ : l ≫ c = a ≫ l') (w₂ : k ≫ c = d ≫ k'),
      StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence a → StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence c →
      StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence d →
        StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence (pullback.map l k l' k' a d c w₁ w₂)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro R _ W₁ W₂ _ _ r hinv F G _ _ f hf
    exact KanLim.weak_limMap_of_inverse (r := r) hinv (F := F) (G := G) f hf
  · intro I X Y _ _ f hf
    exact KanLim.weak_pi_map f hf
  · intro X Y hX hY hXf hYf f hf
    exact KanLim.weak_limMap_tower hX hY (fun n => (fibration_iff _).1 (hXf n))
      (fun n => (fibration_iff _).1 (hYf n)) f hf
  · intro A C D A' C' D' _ hC _ _ hC' _ l k hk l' k' hk' a c d w₁ w₂ ha hc hd
    exact KanLim.weak_pullback_map hC hC' l k l' k' ((fibration_iff _).1 hk)
      ((fibration_iff _).1 hk') a c d w₁ w₂ ha hc hd

end StableAdams.SectionedFibrationClassification
