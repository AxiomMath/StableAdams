module

public import StableAdams.AlgebraicTopology.GammaSpace.Rectification.Defs
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.SimplicialObject.Bisimplicial.ExtraDegeneracy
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

Universe-general: the label universe is an arbitrary `u`.
-/

open CategoryTheory Opposite Simplicial

noncomputable section

universe u

namespace StableAdams.GammaSpaceHomotopyTheory.UniverseGeneralGammaRectification.Rect

open StableAdams.GammaSpaceHomotopyTheory.MonadicBarRectification.MBar StableAdams.GammaSpaceHomotopyTheory.MonadicBarRectification.PW StableAdams.GammaSpaceHomotopyTheory.UniverseGeneralGammaRectification.DiagAlg StableAdams.GammaSpaceHomotopyTheory.MonadicBarRectification.Cyl StableAdams.GammaSpaceHomotopyTheory.UniverseGeneralGammaRectification.PowerDiag StableAdams.GammaSpaceHomotopyTheory.UniverseGeneralGammaRectification.PiSegal StableAdams.GammaSpaceHomotopyTheory.UniverseGeneralGammaRectification.Coend StableAdams.GammaSpaceHomotopyTheory.UniverseGeneralFreeAlgebraMonad.FreeEU StableAdams.GammaSpaceHomotopyTheory.UniverseGeneralGammaRectification.FreeE

/-! ### Naturality -/

lemma barMapX_augAlg {X Y : Dmonad.{u}.Algebra} (f : X ⟶ Y) :
    barMapX (freeMod Dmonad) f ≫ augAlg Y = augAlg X ≫ (SimplicialObject.const _).map f := by
  ext n : 2
  change Dmonad.map (pwm Dmonad _ f.f) ≫ augApp Y _ = augApp X _ ≫ f.f
  have := M_pwm f (n.unop.len + 1) 0 (fun _ => 0)
  rw [pwm_zero, pwm_succ] at this
  exact this.symm

lemma constIsoD_nat {X Y : Dmonad.{u}.Algebra} (f : X ⟶ Y) :
    diagAlgD.map ((toPW SimplexCategoryᵒᵖ Dmonad).map ((SimplicialObject.const _).map f)) ≫
      (constIsoD Y).hom = (constIsoD X).hom ≫ f :=
  Monad.Algebra.Hom.ext <| ObjectProperty.hom_ext _ <| NatTrans.ext <| funext fun _ =>
    NatTrans.ext <| funext fun _ => Pointed.Hom.ext rfl

/-- **The augmentation `ε : diag B(D, D, X) → X`, natural in `X`.** -/
def epsD : Bdiag ⟶ 𝟭 Dmonad.{u}.Algebra where
  app X := epsDApp X
  naturality X Y f := by
    change diagAlgD.map ((toPW SimplexCategoryᵒᵖ Dmonad).map (barMapX (freeMod Dmonad) f)) ≫
      diagAlgD.map ((toPW SimplexCategoryᵒᵖ Dmonad).map (augAlg Y)) ≫ (constIsoD Y).hom =
      (diagAlgD.map ((toPW SimplexCategoryᵒᵖ Dmonad).map (augAlg X)) ≫ (constIsoD X).hom) ≫ f
    rw [← Functor.map_comp_assoc, ← Functor.map_comp, barMapX_augAlg, Functor.map_comp,
      Functor.map_comp, Category.assoc, constIsoD_nat, Category.assoc]

lemma epsD_app (X : Dmonad.{u}.Algebra) : epsD.app X = epsDApp X := rfl

/-! ### Weakness -/

/-- The augmented object `B(D, D, X) → X` built on the forgetful image of the algebra bar. -/
def augBar' (X : Dmonad.{u}.Algebra) : SimplicialObject.Augmented RedPi where
  left := BDD X ⋙ Dmonad.forget
  right := X.A
  hom :=
    { app := fun n => augApp X n.unop.len
      naturality := fun n n' θ => by
        change (Act X (freeMod Dmonad) _ _ _).f ≫ augApp X _ = augApp X _ ≫ 𝟙 _
        rw [Category.comp_id, Act_free_f]
        exact augApp_nat X (p := n'.unop.len) (q := n.unop.len) θ.unop }

/-- `augBar' X ≅ augBar X` (identity components). -/
def augBarIso (X : Dmonad.{u}.Algebra) : augBar X ≅ augBar' X :=
  Comma.isoMk (barCompIso X (freeMod Dmonad) Dmonad.forget) (Iso.refl _)
    (NatTrans.ext <| funext fun _ => by
      change 𝟙 _ ≫ augApp X _ = augApp X _ ≫ 𝟙 _
      rw [Category.id_comp, Category.comp_id])

/-- Its extra degeneracy. -/
def extraDeg' (X : Dmonad.{u}.Algebra) : (augBar' X).ExtraDegeneracy :=
  SimplicialObject.Augmented.ExtraDegeneracy.ofIso (augBarIso X) (extraDeg X)

/-- Evaluation at `𝐧` followed by forgetting the basepoint. -/
abbrev evSSet (n : PiCat) : RedPi ⥤ SSet.{u} :=
  redProp.ι ⋙ (evaluation PiCat PtSSet.{u}).obj n ⋙ PtSSet.toSSet

/-- **`diag B(D, D, X) → X` is an objectwise weak equivalence** (for every `D`-algebra). -/
theorem epsD_weak (X : Dmonad.{u}.Algebra) : DiagWeak (epsD.app X).f := by
  intro n
  have h := weak_diag_of_extraDegeneracy
    (((SimplicialObject.Augmented.whiskering RedPi SSet.{u}).obj (evSSet n)).obj (augBar' X))
    ((extraDeg' X).map (evSSet n))
  exact h

end StableAdams.GammaSpaceHomotopyTheory.UniverseGeneralGammaRectification.Rect
