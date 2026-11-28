module

public import StableAdams.AlgebraicTopology.Spectra.Sequential.HomotopyColimit.Bar.ReducedLevel
import Mathlib.CategoryTheory.Monoidal.Mon
import StableAdams.AlgebraicTopology.AdamsConjecture.UniversalSphereBundle.CollapseQuotient.BaseChange
import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.Coproduct
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Limits Simplicial StableAdams.GammaSpaceHomotopyTheory
open StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockDiagram.ThmA

noncomputable section
universe u
namespace StableAdams.PLocalStableAdamsConjecture.OrbitIndex.Ray
set_option backward.isDefEq.respectTransparency false

variable {I A : Type u} [SmallCategory I] [SmallCategory A]

def barPoint (F : I ⥤ PtSSet.{u}) : (Δ[0] : SSet.{u}) ⟶ reducedLevelBar F :=
  pushout.inr (barBaseSection F) (toPt _)

private def simplexPoint (n : SimplexCategoryᵒᵖ) : (Δ[0] : SSet.{u}).obj n :=
  SSet.stdSimplex.objEquiv.symm (SimplexCategory.const _ _ 0)

def pointedLevelBar (F : I ⥤ PtSSet.{u}) : PtSSet.{u} where
  obj n := Pointed.of ((barPoint F).app n (simplexPoint n))
  map {n m} θ := ⟨(reducedLevelBar F).map θ, by
    change (reducedLevelBar F).map θ ((barPoint F).app n _) = (barPoint F).app m _
    rw [← NatTrans.naturality_apply]
    exact congrArg ((barPoint F).app m) (Subsingleton.elim _ _)⟩
  map_id n := Pointed.Hom.ext (funext fun x => (reducedLevelBar F).map_id_apply n x)
  map_comp f g := Pointed.Hom.ext (funext fun x => (reducedLevelBar F).map_comp_apply f g x)

theorem barPoint_reindex (v : A ⥤ I) (F : I ⥤ PtSSet.{u}) :
    barPoint (v ⋙ F) ≫ reducedLevelBarReindex v F = barPoint F := by
  simp [barPoint, reducedLevelBarReindex, pushout.map]

def pointedLevelBarReindex (v : A ⥤ I) (F : I ⥤ PtSSet.{u}) :
    pointedLevelBar (v ⋙ F) ⟶ pointedLevelBar F where
  app n := ⟨(reducedLevelBarReindex v F).app n,
    ConcreteCategory.congr_hom (NatTrans.congr_app (barPoint_reindex v F) n) (simplexPoint n)⟩
  naturality _ _ θ := Pointed.Hom.ext (funext fun x =>
    NatTrans.naturality_apply (reducedLevelBarReindex v F) θ x)

end StableAdams.PLocalStableAdamsConjecture.OrbitIndex.Ray
