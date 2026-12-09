module

public import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.Basic
import Mathlib.Tactic.Measurability.Init
import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.TwoOutOfThree

@[expose] public section

/-!
# Two-out-of-three for simplicial weak equivalences and level weak equivalences
-/

open CategoryTheory

universe u

namespace StableAdams.GammaSpaceHomotopyTheory

namespace SSetW

instance : (weakEquivalences.{u}).HasTwoOutOfThreeProperty where
  comp_mem _ _ hf hg := IsWeakEquivalence.comp hf hg
  of_postcomp _ _ hg hfg := IsWeakEquivalence.of_comp_left hg hfg
  of_precomp _ _ hf hfg := IsWeakEquivalence.of_comp_right hf hfg

instance : (weakEquivalences.{u}).RespectsIso :=
  MorphismProperty.respectsIso_of_isStableUnderComposition isomorphisms_le

end SSetW

end StableAdams.GammaSpaceHomotopyTheory
