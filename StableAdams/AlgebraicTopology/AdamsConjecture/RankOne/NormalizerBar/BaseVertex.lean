module

public import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.RankOneFiber.SphereFiber
import Mathlib.Tactic.Linter.HaveILetI
import Mathlib.Tactic.ReduceModChar
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Simplicial StableAdams.ArithmeticFractureSquare StableAdams.ArithmeticFractureSquare.PointNerve
open StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneFull
open StableAdams.AlgebraicPermutativeCategories

noncomputable section
set_option autoImplicit false

namespace StableAdams.RankOneFiberDegree

variable (H : Type) [TopologicalSpace H] [Group H] [IsTopologicalGroup H]

def analyticBarUnitVertex : (diagSing (topDiag (trivTopAct H))) _⦋0⦌ :=
  (((topDiag (trivTopAct H)).obj (Opposite.op (SimplexCategory.mk 0))).toSSetObjEquiv (Opposite.op (SimplexCategory.mk 0))).symm
    (ContinuousMap.const _ (PUnit.unit, fun _ : Fin 0 ↦ (1 : H)))

theorem analyticBarZero_subsingleton :
    Subsingleton ((diagSing (topDiag (trivTopAct H))) _⦋0⦌) := by
  letI : Subsingleton ((topDiag (trivTopAct H)).obj (Opposite.op (SimplexCategory.mk 0))) :=
    inferInstanceAs (Subsingleton (PUnit × (Fin 0 → H)))
  exact ⟨fun a b ↦ (((topDiag (trivTopAct H)).obj (Opposite.op (SimplexCategory.mk 0))).toSSetObjEquiv (Opposite.op (SimplexCategory.mk 0))).injective
    (ContinuousMap.ext fun _ ↦ Subsingleton.elim _ _)⟩

theorem diagSing_constBase (X : SimplexCategoryᵒᵖ ⥤ TopCat.{0}) :
    diagSingMap (constBase H X) = SSet.const (analyticBarUnitVertex H) := by
  refine NatTrans.ext (funext fun s ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_)
  apply (((topDiag (trivTopAct H)).obj s).toSSetObjEquiv s).injective
  ext t
  change ((PUnit.unit, fun _ : Fin s.unop.len ↦ (1 : H)) :
    (topDiag (trivTopAct H)).obj s) = (PUnit.unit, fun _ ↦ (1 : H)⁻¹ * 1)
  simp only [inv_one, one_mul]

end StableAdams.RankOneFiberDegree
