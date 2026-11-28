/-
Copyright (c) 2026 AxiomMath. All rights reserved.
-/
module

public import StableAdams.Topology.Sheaves.ConstantSheaf.ClosedRestriction
public import StableAdams.Algebra.Homology.DerivedCategory.Ext.ExactAdjunction
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The derived adjunction for a closed stratum and restriction of classes

Let `i : Z ⟶ X` be injective and closed with finite fibres, for instance the inclusion of the closed stratum
`V(h)^an ⊆ Spec(A)^an`. Then `i_*` is exact and preserves injectives, so the derived adjunction (`extAdj_bijective`) gives `Ext^n(F, i_* G) ≃ Ext^n(i^* F, G)` (`extAdj_bijective_push`).

For a class `c ∈ Ext^n(F, M_X)` with constant coefficients, its composite with the restriction
`restrC : M_X ⟶ i_* M_Z` corresponds under this bijection to its **restriction**
`resZ c = i^*(c) ∘ (i^* M_X ≅ M_Z)` (`extAdj_restrC`).
-/

noncomputable section

open CategoryTheory Limits TopologicalSpace Opposite Abelian StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.SheafComparison

namespace StableAdams.EtaleHomotopyType.ConstructibleEffacement

open StableAdams.EtaleHomotopyType.FiniteAnalytic

variable {Z X : TopCat.{0}} (i : Z ⟶ X)

instance preservesInjectiveObjects_oPush : (oPush i).PreservesInjectiveObjects :=
  ⟨fun hI => injective_oPush i _ hI⟩

/-- **The derived adjunction for a finite closed map**: `Ext^n(F, i_* G) ≃ Ext^n(i^* F, G)`. -/
theorem extAdj_bijective_push (hi : IsFiniteClosed i) (F : OSh X) (G : OSh Z) (n : ℕ) :
    Function.Bijective (extAdj.{0} (oAdj i) F G n) := by
  have : (oPush i).PreservesHomology := preservesHomology_pushforward i hi
  have : PreservesFiniteColimits (oPush i) := Functor.preservesFiniteColimits_of_preservesHomology _
  exact extAdj_bijective (oAdj i) F G n

variable (M : AddCommGrpCat.{0})

/-- The restriction `i^*(c) ∘ (i^* M_X ≅ M_Z)` of a class with constant coefficients. -/
def resZ {F : OSh X} {n : ℕ}
    (c : Ext.{0} F ((constantSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}).obj M) n) :
    Ext.{0} ((oPull i).obj F) ((constantSheaf (Opens.grothendieckTopology Z) AddCommGrpCat.{0}).obj M) n :=
  (c.mapExactFunctor (oPull i)).comp (Ext.mk₀ (constPullIso i M).hom) (add_zero n)

/-- **The closed part of a class is its restriction to the stratum.** -/
theorem extAdj_restrC (hi : IsFiniteClosed i) {F : OSh X} {n : ℕ}
    (c : Ext.{0} F ((constantSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}).obj M) n) :
    extAdj.{0} (oAdj i) F _ n (c.comp (Ext.mk₀ (restrC i M)) (add_zero n)) = resZ i M c := by
  have : (oPush i).PreservesHomology := preservesHomology_pushforward i hi
  have : PreservesFiniteColimits (oPush i) := Functor.preservesFiniteColimits_of_preservesHomology _
  rw [extAdj_apply, Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀, Ext.comp_assoc_of_third_deg_zero,
    Ext.mk₀_comp_mk₀, resZ]
  congr 2
  rw [restrC, cUnit, Functor.map_comp, Category.assoc]
  erw [(oAdj i).counit_naturality]
  rw [← Category.assoc]
  erw [(oAdj i).left_triangle_components]
  rw [Category.id_comp]

end StableAdams.EtaleHomotopyType.ConstructibleEffacement
