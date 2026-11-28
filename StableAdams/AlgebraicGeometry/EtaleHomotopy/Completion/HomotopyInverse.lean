module

public import StableAdams.AlgebraicGeometry.EtaleHomotopy.Completion.CechLegNaturality
public import Mathlib.Order.CompletePartialOrder
public import StableAdams.AlgebraicTopology.HomotopyLimit.BousfieldKan.LeftAdjoint
import Mathlib.Tactic.Lemma
import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.TwoOutOfThree
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Homotopy equivalences for `HoLim.Homotopic` are weak equivalences

* `isWeakEquivalence_iff_of_homotopic`: weak equivalences are invariant under `HoLim.Homotopic`;
* `isWeakEquivalence_of_homotopic`: a map with a homotopy inverse, in the sense of
  `HoLim.Homotopic`, is a weak equivalence.

The only hypothesis is `SSet.anodyneExtensions ≤ SSetW.weakEquivalences`, which is
`StableAdams.GammaSpaceHomotopyTheory.KanQuillen.anodyneExtensions_le_weakEquivalences`.
-/

noncomputable section

universe u t

open CategoryTheory Opposite Simplicial MonoidalCategory SSet StableAdams.GammaSpaceHomotopyTheory

namespace StableAdams.EtaleHomotopyType

namespace HoLim

/-- A homotopy from an equality. -/
def homotopyOfEq {X Y : SSet.{t}} {f g : X ⟶ Y} (h : f = g) : SSet.Homotopy f g :=
  mkHomotopy (CartesianMonoidalCategory.fst _ _ ≫ f) (by simp) (by simp [h])

variable (hA : SSet.anodyneExtensions.{t} ≤ SSetW.weakEquivalences)
include hA

/-- Weak equivalences are invariant under `Homotopic`. -/
lemma isWeakEquivalence_iff_of_homotopic {X Y : SSet.{t}} {f g : X ⟶ Y} (h : Homotopic f g) :
    SSetW.IsWeakEquivalence f ↔ SSetW.IsWeakEquivalence g := by
  induction h with
  | rel _ _ H => exact ⟨isWeakEquivalence_of_homotopy hA H.some,
      isWeakEquivalence_of_homotopy' hA H.some⟩
  | refl => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- **A homotopy equivalence is a weak equivalence**, for the homotopy relation `Homotopic`. -/
lemma isWeakEquivalence_of_homotopic {X Y : SSet.{t}} (f : X ⟶ Y) (g : Y ⟶ X)
    (h₁ : Homotopic (f ≫ g) (𝟙 X)) (h₂ : Homotopic (g ≫ f) (𝟙 Y)) :
    SSetW.IsWeakEquivalence f := by
  have hgf := (isWeakEquivalence_iff_of_homotopic hA h₁).2 (SSetW.isWeakEquivalence_id X)
  have hfg := (isWeakEquivalence_iff_of_homotopic hA h₂).2 (SSetW.isWeakEquivalence_id Y)
  unfold SSetW.IsWeakEquivalence at hgf hfg ⊢
  rw [CategoryTheory.Functor.map_comp, TopCat.hom_comp] at hgf hfg
  exact IsWeakHomotopyEquivalence.of_comp_of_comp hgf hfg

end HoLim

open HoLim

variable {Ω : Type u} [Field Ω] (C : SSet.{u} ⥤ SSet.{u})

end StableAdams.EtaleHomotopyType
