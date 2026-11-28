module

public import StableAdams.AlgebraicTopology.BarConstruction.TwoSided.CompactlyGenerated.MonoidBarContraction
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.Order.CompletePartialOrder
public import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.Basic
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.SimplicialSet.WeakHomotopyEquivalence.SimplicialHomotopy
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Weak-equivalence conclusions of simplicial homotopy equivalences

* The last-fiber inclusion of a coCartesian fibration with Kan fibers over a base simplex is a
  Kan–Quillen weak equivalence (`proof-kan-fiber-cocartesian-simplex-contraction`, final sentence).
* The augmentations `diag Sing B(F, G, G) → Sing F` and `diag Sing B(H, H, ∗) → ∗` and their sections
  are Kan–Quillen weak equivalences (`proof-singular-regular-monoid-bar-contraction`, final sentence).

Both by `simplicial_homotopy_equivalence_weak`.
-/

open CategoryTheory Limits Simplicial MonoidalCategory CartesianMonoidalCategory

namespace StableAdams.SectionedFibrationClassification

universe u

open SimpWeak StableAdams.GammaSpaceHomotopyTheory

lemma bot_tensor_ext {X Y : SSet.{u}} (f g : ((⊥ : X.Subcomplex) : SSet.{u}) ⊗ Δ[1] ⟶ Y) : f = g := by
  ext U ⟨⟨x, hx⟩, _⟩
  exact hx.elim

/-- A retraction `ι ≫ ρ = 1` with a homotopy `1 ≃ ρ ≫ ι` makes both maps weak. -/
lemma weak_of_retraction_homotopy {A C : SSet.{u}} (ι : A ⟶ C) (ρ : C ⟶ A) (h : ι ≫ ρ = 𝟙 A)
    (H : SSet.Homotopy (𝟙 C) (ρ ≫ ι)) : SSetW.IsWeakEquivalence ι ∧ SSetW.IsWeakEquivalence ρ :=
  simplicial_homotopy_equivalence_weak ι ρ (h ▸ Relation.EqvGen.refl _)
    (Relation.EqvGen.symm _ _ (SimpHomotopic.of_homotopy H))

open KBar in
/-- **The bar augmentations are weak.** For a continuous right action `α` of a monoid on a k-space,
the augmentation `diag Sing B(F, G, G) → Sing F` and its section are Kan–Quillen weak equivalences;
for a k-continuous monoid `H`, so are `diag Sing B(H, H, ∗) → ∗` and its section. -/
theorem singular_regular_monoid_bar_weak :
    (∀ {F G : Type u} [TopologicalSpace F] [TopologicalSpace G] [Monoid G] [UCompactlyGeneratedSpace.{u} F]
      (α : KRightAction F G), SSetW.IsWeakEquivalence α.barAug ∧ SSetW.IsWeakEquivalence α.barSec) ∧
    (∀ {H : Type u} [TopologicalSpace H] [Monoid H] (hmul : KContinuous₂ (fun a b : H => a * b)),
      SSetW.IsWeakEquivalence (ptBarAug hmul) ∧ SSetW.IsWeakEquivalence (ptBarSec hmul)) := by
  refine ⟨fun α => ?_, fun hmul => ?_⟩
  · obtain ⟨h₁, ⟨H⟩⟩ := singular_regular_monoid_bar_contraction_k.1 α
    exact (weak_of_retraction_homotopy _ _ h₁ H).symm
  · obtain ⟨h₁, ⟨H⟩⟩ := singular_regular_monoid_bar_contraction_k.2 hmul
    exact (simplicial_homotopy_equivalence_weak _ _ (SimpHomotopic.of_homotopy H)
      (h₁ ▸ Relation.EqvGen.refl _))

end StableAdams.SectionedFibrationClassification
