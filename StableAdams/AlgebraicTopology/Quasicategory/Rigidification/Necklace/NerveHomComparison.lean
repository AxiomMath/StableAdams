module

public import StableAdams.AlgebraicTopology.Quasicategory.Rigidification.Necklace.Basic
public import StableAdams.AlgebraicTopology.SimplicialSet.Nerve.QuillenTheoremA.StructuredArrow
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.Quasicategory.Rigidification.Necklace.BarNerveAugmentation
import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.TwoOutOfThree
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The necklace category models the rigidification hom

The two augmentations of the necklace bar give the natural zigzag of weak equivalences
`𝔖K(x, y) ← diag B_K(x, y) → N 𝒩_K(x, y)`. Consequently (**`necNerve_wcontr_iff`**) the nerve of
`𝒩_K(x, y)` is weakly contractible exactly when `𝔖K(x, y)` is. This is the comma-fibre input of
`rigidification-contractible-gadget-nerve-comparison`: for a gadget `H` (with `𝔖H(α, ω) ≃ *`),
`N 𝒩_H(α, ω)` is weakly contractible.
-/

open CategoryTheory Simplicial Opposite

namespace StableAdams.GammaSpaceHomotopyTheory.NecklaceBarConstruction

universe u

open StableAdams.GammaSpaceHomotopyTheory.RigidificationAdjunction StableAdams.GammaSpaceHomotopyTheory.FlaggedNecklaceCategory StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockDiagram.ThmA StableAdams.GammaSpaceHomotopyTheory.Bisimplicial

lemma wcontr_of_weak_source {X Y : SSet.{u}} (f : X ⟶ Y) (hf : SSetW.IsWeakEquivalence f)
    (hX : WContr X) : WContr Y := by
  have e : toPt X = f ≫ toPt Y := SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  unfold WContr at hX ⊢
  rw [e] at hX
  exact SSetW.IsWeakEquivalence.of_comp_right hf hX

/-- **`N 𝒩_K(x, y)` is weakly contractible iff `𝔖K(x, y)` is.** -/
theorem necNerve_wcontr_iff (K : SSet.{u}) (x y : K _⦋0⦌) :
    WContr (nerve (NecO K x y)) ↔
      WContr (EnrichedCategory.Hom (V := SSet.{u}) (Rig.mk x : Rig K) (Rig.mk y) : SSet.{u}) := by
  constructor
  · intro h
    exact wcontr_of_weak_source _ (necklace_bar_aug_weak K x y)
      (wcontr_of_weak _ (necklace_bar_index_weak K x y) h)
  · intro h
    exact wcontr_of_weak_source _ (necklace_bar_index_weak K x y)
      (wcontr_of_weak _ (necklace_bar_aug_weak K x y) h)

end StableAdams.GammaSpaceHomotopyTheory.NecklaceBarConstruction
