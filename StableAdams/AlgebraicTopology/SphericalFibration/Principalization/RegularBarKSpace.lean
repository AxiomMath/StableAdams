module

public import StableAdams.AlgebraicTopology.BarConstruction.TwoSided.CompactlyGenerated.MonoidBarContraction
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.Basic
import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.TrivialFibration
import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.TwoOutOfThree
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The regular bar `B(F, G, G)` in the k-space model

In `StableAdams.SectionedFibrationClassification.KBar` (k-space `F`, any monoid `G` with k-continuous multiplication and action; no weak
Hausdorffness):

* `isWeak_of_section`: a strict section with a (realization-)homotopy `σa ≃ 1` gives a Kan–Quillen weak equivalence;
* **`isWeak_barAug`**: `diag Sing B(F, G, G) → Sing F` is a weak equivalence (from
  `KRightAction.barAug_homotopyEquiv`).

`isWeak_diagAug_regAug` transports this to the CGWH regular bar of the principalization proof.
-/

open CategoryTheory Opposite Simplicial StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.KBar

noncomputable section

universe u

namespace StableAdams.ConnectiveComplexKTheory.Principalization

/-! ### Strict sections and weak equivalences -/

/-- A map with a strict section whose other composite is (realization-)homotopic to the identity is a
Kan–Quillen weak equivalence. -/
theorem isWeak_of_section {A B : SSet.{u}} (a : A ⟶ B) (sc : B ⟶ A) (h1 : sc ≫ a = 𝟙 _)
    (hh : ((SSet.toTop.map (a ≫ sc)).hom).Homotopic (SSet.toTop.map (𝟙 A)).hom) :
    StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence a := by
  have c1 : (SSet.toTop.map sc).hom.comp (SSet.toTop.map a).hom = (SSet.toTop.map (a ≫ sc)).hom := by
    rw [Functor.map_comp]; rfl
  have c2 : (SSet.toTop.map a).hom.comp (SSet.toTop.map sc).hom = (SSet.toTop.map (sc ≫ a)).hom := by
    rw [Functor.map_comp]; rfl
  have e1 : (SSet.toTop.map (𝟙 A)).hom = ContinuousMap.id _ := by
    rw [CategoryTheory.Functor.map_id]; rfl
  have e2 : (SSet.toTop.map (𝟙 B)).hom = ContinuousMap.id _ := by
    rw [CategoryTheory.Functor.map_id]; rfl
  let e : ContinuousMap.HomotopyEquiv (SSet.toTop.obj A) (SSet.toTop.obj B) :=
    { toFun := (SSet.toTop.map a).hom
      invFun := (SSet.toTop.map sc).hom
      left_inv := by rw [c1, ← e1]; exact hh
      right_inv := by rw [c2, h1, e2] }
  exact StableAdams.GammaSpaceHomotopyTheory.IsWeakHomotopyEquivalence.of_homotopyEquiv e

/-! ### The right bar `B(F, G, G)` in the k-space model -/

section Right

variable {F G : Type u} [TopologicalSpace F] [TopologicalSpace G] [Monoid G] [UCompactlyGeneratedSpace.{u} F]
  (α : KRightAction F G)

/-- **`diag Sing B(F, G, G) → Sing F` is a weak equivalence** (k-space `F`, any monoid `G`). -/
theorem isWeak_barAug : StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence α.barAug := by
  obtain ⟨h1, ⟨H'⟩⟩ := α.barAug_homotopyEquiv
  exact isWeak_of_section _ _ h1 (StableAdams.GammaSpaceHomotopyTheory.KanQuillen.homotopic_of_homotopy H'.h H'.h₀ H'.h₁).symm

end Right

end StableAdams.ConnectiveComplexKTheory.Principalization
