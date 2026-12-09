module

public import StableAdams.AlgebraicTopology.BarConstruction.TopologicalMonoid.LoopSpace.FiberLoopMap
import StableAdams.AlgebraicTopology.Completion.ModP.EilenbergMacLane.Torsion
import StableAdams.Tactic.Extensions

@[expose] public section

noncomputable section

open CategoryTheory Limits Topology MonoidalCategory Simplicial
open StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.KBar StableAdams.SectionedFibrationClassification.CBar.KB
open StableAdams.GammaSpaceHomotopyTheory.KanQuillen

universe u

namespace StableAdams.LocalizedTwoSphere.PositiveBar

variable (G : Type u) [TopologicalSpace G] [Monoid G]
  [UCompactlyGeneratedSpace.{u} G]
  (hmul : KContinuous₂ (fun a b : G => a * b))

def fromKParameter : TopCat.toSSet.obj (TopCat.of (KSpace G)) ⟶
    (parameterCategory G).singNerve :=
  TopCat.toSSet.map (TopCat.ofHom (StableAdams.GammaSpaceHomotopyTheory.RestrictedEndRoofComparison.ofK G)) ≫ (parameterIso G).inv

def pointProjectionFunctor : KArrowFunctor (pointBar hmul) (barCategory G hmul) :=
  ((addRegularPoint G hmul).functor.comp
    (kExtraProj (β := pointAction G) (diagonalRegular_action G hmul)).functor).comp
      (dropBasePoint G hmul)

theorem projection_mk₁ (g : G) (i j : Fin 2) (f : i ⟶ j) :
    (pointProjectionFunctor G hmul).morMap
      (((((ComposableArrows.mk₁ (ptContraction hmul).toNatTrans).map f).app
        (show (pointBar hmul).Obj from (g,PUnit.unit))) ≫
        ((ComposableArrows.mk₁ (ptContraction hmul).toNatTrans).obj j).map
          (𝟙 (show (pointBar hmul).Obj from (g,PUnit.unit))) :
        ArrowCat.Hom _ _ _).val) =
    (((((ComposableArrows.mk₁ (positiveTransformation G hmul).toNatTrans).map f).app
      (show (parameterCategory G).Obj from g)) ≫
      ((ComposableArrows.mk₁ (positiveTransformation G hmul).toNatTrans).obj j).map
        (𝟙 (show (parameterCategory G).Obj from g)) : ArrowCat.Hom _ _ _).val) := by
  fin_cases i <;> fin_cases j
  · rfl
  · rfl
  · exact False.elim ((by decide : ¬ (1 : Fin 2) ≤ 0) (leOfHom f))
  · rfl

theorem projection_level_positive {n : ℕ} (a : Fin (n+1) ⥤ Fin 2) (g : G) :
    (pointProjectionFunctor G hmul).levelMap n
      ((ptContraction hmul).levelHomotopy a ((pointBar hmul).constString (g,PUnit.unit) n)) =
    (positiveTransformation G hmul).levelHomotopy a
      ((parameterCategory G).constString g n) := by
  refine CategoryTheory.Functor.ext (fun _ => rfl) fun i j f => ?_
  apply ArrowCat.hom_ext
  refine Eq.trans ?_ (ArrowCat.eqToHom_comp_comp_eqToHom_val _ _ _).symm
  dsimp only [KArrowFunctor.levelMap, KArrowFunctor.toFunctor,
    KArrowFunctor.ContNatTrans.levelHomotopy, KArrowFunctor.ContNatTrans.stringFunctor,
    Functor.comp_map, Functor.prod'_map, Functor.uncurry_obj_map]
  dsimp only [Functor.prod'_obj, KArrowCat.constString, Functor.const]
  exact projection_mk₁ G hmul g (a.obj i) (a.obj j) (a.map f)

theorem regular_projection_positive_prism :
    ((regularFibreIso G hmul).hom ≫ (regularFibre G hmul).ι) ▷ Δ[1] ≫
        regularContractionPrism G hmul ≫ regularProjection G hmul ≫
        (regularBaseIso G hmul).hom =
      fromKParameter G ▷ Δ[1] ≫ positivePrism G hmul := by
  ext Δ ⟨σ,α⟩
  apply (TopCat.toSSetObjEquiv ((barCategory G hmul).internalNerve.obj Δ) Δ).injective
  ext t
  exact projection_level_positive G hmul
    (SimplexCategory.toCat.map (SSet.stdSimplex.objEquiv α)).toFunctor
    ((TopCat.toSSetObjEquiv (TopCat.of (KSpace G)) Δ σ) t)

end StableAdams.LocalizedTwoSphere.PositiveBar
