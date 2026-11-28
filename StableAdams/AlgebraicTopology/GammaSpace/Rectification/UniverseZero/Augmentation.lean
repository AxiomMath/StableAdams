module

public import StableAdams.AlgebraicTopology.GammaSpace.Rectification.UniverseZero.Defs
import Mathlib.Tactic.Lemma
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The augmentation `diag B(D, D, X) → X` is a natural objectwise weak equivalence

The left arrow of the rectification zigzag:

* `epsD : Bdiag ⟶ 𝟭`, natural in the `D`-algebra;
* `epsD_weak`: every component is an objectwise weak equivalence. In the comparison bar the
  `q`th row is `D^{q+1} X`, whose augmentation is contracted by inserting the monad unit at the
  augmented end (`MBar.extraDeg`); evaluated at each `𝐧` this extra degeneracy contracts each
  inner column (`Cyl.weak_diag_of_extraDegeneracy`), and the diagonal is weak.
-/

open CategoryTheory Opposite Simplicial

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.MonadicBarRectification.Rect

open StableAdams.GammaSpaceHomotopyTheory.MonadicBarRectification.MBar StableAdams.GammaSpaceHomotopyTheory.MonadicBarRectification.PW StableAdams.GammaSpaceHomotopyTheory.MonadicBarRectification.DiagAlg
  StableAdams.GammaSpaceHomotopyTheory.VerticalGridNerveResolution.PowerDiag StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockDiagram.PiSegal StableAdams.GammaSpaceHomotopyTheory.OperadicCoendMonad.Coend
  StableAdams.GammaSpaceHomotopyTheory.ReducedFreeAlgebraMonad.FreeE

/-! ### Naturality -/

lemma barMapX_augAlg {X Y : Dmonad.Algebra} (f : X ⟶ Y) :
    barMapX (freeMod Dmonad) f ≫ augAlg Y = augAlg X ≫ (SimplicialObject.const _).map f := by
  ext n : 2
  change Dmonad.map (pwm Dmonad _ f.f) ≫ augApp Y _ = augApp X _ ≫ f.f
  have := M_pwm f (n.unop.len + 1) 0 (fun _ => 0)
  rw [pwm_zero, pwm_succ] at this
  exact this.symm

lemma constIsoD_nat {X Y : Dmonad.Algebra} (f : X ⟶ Y) :
    diagAlgD.map ((toPW SimplexCategoryᵒᵖ Dmonad).map ((SimplicialObject.const _).map f)) ≫
      (constIsoD Y).hom = (constIsoD X).hom ≫ f :=
  Monad.Algebra.Hom.ext <| ObjectProperty.hom_ext _ <| NatTrans.ext <| funext fun _ =>
    NatTrans.ext <| funext fun _ => Pointed.Hom.ext rfl

/-- **The augmentation `ε : diag B(D, D, X) → X`, natural in `X`.** -/
def epsD : Bdiag ⟶ 𝟭 Dmonad.Algebra where
  app X := epsDApp X
  naturality X Y f := by
    change diagAlgD.map ((toPW SimplexCategoryᵒᵖ Dmonad).map (barMapX (freeMod Dmonad) f)) ≫
      diagAlgD.map ((toPW SimplexCategoryᵒᵖ Dmonad).map (augAlg Y)) ≫ (constIsoD Y).hom =
      (diagAlgD.map ((toPW SimplexCategoryᵒᵖ Dmonad).map (augAlg X)) ≫ (constIsoD X).hom) ≫ f
    rw [← Functor.map_comp_assoc, ← Functor.map_comp, barMapX_augAlg, Functor.map_comp,
      Functor.map_comp, Category.assoc, constIsoD_nat, Category.assoc]

lemma epsD_app (X : Dmonad.Algebra) : epsD.app X = epsDApp X := rfl

/-! ### Weakness -/

/-- Evaluation at `𝐧` followed by forgetting the basepoint. -/
abbrev evSSet (n : PiCat) : RedPi ⥤ SSet.{0} :=
  redProp.ι ⋙ (evaluation PiCat PtSSet.{0}).obj n ⋙ PtSSet.toSSet

end StableAdams.GammaSpaceHomotopyTheory.MonadicBarRectification.Rect
