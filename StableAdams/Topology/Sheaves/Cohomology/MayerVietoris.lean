module

public import StableAdams.Topology.Sheaves.Cohomology.MayerVietorisConnecting
import Mathlib.Tactic.Lemma
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Restriction of the zero cohomology class

Restriction of sheaf cohomology classes along `V ≤ U` (`extRes`) sends zero to zero
(`extRes_zero`).
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite TopologicalSpace Abelian StableAdams.EtaleHomotopyType.SheafCech

namespace StableAdams.AlgebraicPermutativeCategories.SheafComparison

variable {X : TopCat.{u}} (F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})

/-- `extRes` of zero. -/
lemma extRes_zero {V U : Opens X} (h : V ≤ U) (m : ℕ) : extRes h (0 : Ext.{u} (freeOpen U) F m) = 0 :=
  Ext.comp_zero _ _ _ _ _

end StableAdams.AlgebraicPermutativeCategories.SheafComparison
