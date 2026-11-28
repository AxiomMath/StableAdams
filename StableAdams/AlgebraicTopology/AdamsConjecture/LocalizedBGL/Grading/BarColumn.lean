module

public import StableAdams.AlgebraicTopology.AdamsConjecture.LocalizedBGL.Grading.Basic
import Mathlib.CategoryTheory.Monoidal.Mon
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The actual grading map on Γ-bar chains

The circle-shift columns at sphere degree zero identify with the original
Γ-levels. Their grading maps give the low-degree column comparison; the outer
zero column is a point, so it supplies the remaining finite boundary conditions.
-/

open CategoryTheory Limits Opposite Simplicial
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.FinPt StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections
open StableAdams.ConnectiveComplexKTheory.GammaConnectivity
noncomputable section
universe u
set_option autoImplicit false
namespace StableAdams.ArithmeticFractureSquare.ClassicalAdams.SegalInterval

/-- At sphere degree zero, the actual circle-shift column is an original Γ-level. -/
def nablaBisZeroColumnIso (B : GammaSpace.{u}) (a : SimplexCategoryᵒᵖ) :
    (nablaBis B 0).obj a ≅ B.obj.obj (smashObj (circle.obj a) (FinPt.of 1)) :=
  NatIso.ofComponents (fun _ => Iso.refl _) (fun {K L} θ => by
    change ((B.obj.map (smashHom (𝟙 (circle.obj a)) (𝟙 (FinPt.of 1)))).app K ≫
        (B.obj.obj (smashObj (circle.obj a) (FinPt.of 1))).map θ) ≫ 𝟙 _ =
      𝟙 _ ≫ (B.obj.obj (smashObj (circle.obj a) (FinPt.of 1))).map θ
    rw [smashHom_id', B.obj.map_id, NatTrans.id_app]
    simp)

/-- The column identification intertwines the literal Γ-bar and Γ-level maps. -/
theorem nablaBisZeroColumnIso_naturality {B C : GammaSpace.{u}} (f : B ⟶ C)
    (a : SimplexCategoryᵒᵖ) :
    (nablaBisMap f 0).app a ≫ (nablaBisZeroColumnIso C a).hom =
      (nablaBisZeroColumnIso B a).hom ≫
        f.hom.app (smashObj (circle.obj a) (FinPt.of 1)) := by
  ext K x
  rfl

/-- The unpointed simplicial column of the actual Γ-bar. -/
abbrev barColumn (B : GammaSpace.{u}) (a : SimplexCategoryᵒᵖ) : SSet.{u} :=
  PtSSet.toSSet.obj ((nablaBis B 0).obj a)

end StableAdams.ArithmeticFractureSquare.ClassicalAdams.SegalInterval
