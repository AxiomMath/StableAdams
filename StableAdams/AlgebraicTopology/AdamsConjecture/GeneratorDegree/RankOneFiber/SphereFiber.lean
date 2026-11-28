module

public import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.RankOneFiber.LabelProjection
import Mathlib.Tactic.ReduceModChar
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The sphere fibre of the rank-one bar: inclusion, constant projection, and the realized sphere `snBlock.Xr 1`
-/

open CategoryTheory CategoryTheory.Limits Simplicial StableAdams.ArithmeticFractureSquare StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections
open StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.FullDomain StableAdams.AlgebraicPermutativeCategories.GradedPermCat Opposite AlgebraicGeometry
open StableAdams.GammaSpaceHomotopyTheory StableAdams.ArithmeticFractureSquare.TeichFrob StableAdams.ArithmeticFractureSquare.PointNerve

attribute [-instance] CategoryTheory.catToReflQuiver

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneFull

set_option maxHeartbeats 4000000

/-! ### The fibre inclusion of a bar nerve space -/

section Fibre

variable {X : SimplexCategoryᵒᵖ ⥤ TopCat.{0}} {H : Type} [TopologicalSpace H] [Group H] [IsTopologicalGroup H]

omit [TopologicalSpace H] [IsTopologicalGroup H] in
theorem prefixProd_one {r : ℕ} (m : Fin (r + 1)) : prefixProd (fun _ : Fin r => (1 : H)) m = 1 := by
  induction m using Fin.induction with
  | zero => exact prefixProd_zero _
  | succ k ih => rw [prefixProd_succ, ih, one_mul]

/-- **The fibre inclusion** `X ⟶ topDiag A`, `x ↦ (x, 1, …, 1)`, of the fibre over the base vertex of `B H`. -/
def fibIncl (A : TopSimpAct X H) : X ⟶ topDiag A where
  app s := TopCat.ofHom ⟨fun x => (x, fun _ => 1), continuous_id.prodMk continuous_const⟩
  naturality s t α := ConcreteCategory.hom_ext _ _ fun x => by
    change (X.map α x, fun _ => (1 : H)) = ((A.D.act t).act ((X ⋙ forget TopCat).map α x)
        (prefixProd (fun _ : Fin s.unop.len => (1 : H)) (α.unop.toOrderHom 0)),
      fun (k : Fin t.unop.len) => (prefixProd (fun _ : Fin s.unop.len => (1 : H)) (α.unop.toOrderHom k.castSucc))⁻¹ *
        prefixProd (fun _ : Fin s.unop.len => (1 : H)) (α.unop.toOrderHom k.succ))
    refine Prod.ext ?_ (funext fun k => ?_)
    · simp only [prefixProd_one]
      exact ((A.D.act t).act_one _).symm
    · simp only [prefixProd_one, inv_one, one_mul]

/-- The constant map of `X` to the base vertex `(*, 1, …, 1)` of `B H`. -/
def constBase (H : Type) [TopologicalSpace H] [Group H] [IsTopologicalGroup H] (X : SimplexCategoryᵒᵖ ⥤ TopCat.{0}) :
    X ⟶ topDiag (trivTopAct H) where
  app s := TopCat.ofHom ⟨fun _ => (PUnit.unit, fun _ => 1), continuous_const⟩
  naturality s t α := ConcreteCategory.hom_ext _ _ fun _ => by
    change ((PUnit.unit, fun _ => (1 : H)) : (topDiag (trivTopAct H)).obj t) =
      (PUnit.unit, fun (k : Fin t.unop.len) =>
        (prefixProd (fun _ : Fin s.unop.len => (1 : H)) (α.unop.toOrderHom k.castSucc))⁻¹ *
        prefixProd (fun _ : Fin s.unop.len => (1 : H)) (α.unop.toOrderHom k.succ))
    refine Prod.ext rfl (funext fun k => ?_)
    simp only [prefixProd_one, inv_one, one_mul]

/-- **The fibre inclusion followed by the bar projection is constant at the base vertex.** -/
theorem fibIncl_forget (A : TopSimpAct X H) :
    fibIncl A ≫ (forgetCoord A).topDiagHom = constBase H X :=
  NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl)

end Fibre

/-! ### The rank-one sphere fibre is `sphTop 1`, realized `snBlock.Xr 1` -/

/-! ### The literal power action on the sphere fibre -/

end StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneFull
