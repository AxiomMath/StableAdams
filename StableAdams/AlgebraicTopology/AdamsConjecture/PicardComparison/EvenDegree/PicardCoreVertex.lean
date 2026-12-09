module

public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.PicardMap.LocalSphereInvertible
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory MonoidalCategory Simplicial Opposite SSet
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.PtSSet StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.RelNerve StableAdams.SectionedFibrationClassification.CBar
open StableAdams.PicardGammaSpace StableAdams.AlgebraicPermutativeCategories.PicardCore
open StableAdams.ArithmeticFractureSquare.ArithmeticFracture StableAdams.ConnectiveComplexKTheory.ContData StableAdams.ConnectiveComplexKTheory.SymStab
open StableAdams.SymmetricMonoidalLocalization.DerivedSymmetric StableAdams.SymmetricMonoidalLocalization.CentralMonoidal

noncomputable section

namespace StableAdams.EvenPicardSpectrum.MayRectification

local notation "X" p => singularLocalTwoSphere p

private abbrev sphereMayOperatorBarPicardLift (p : ℕ) [Fact p.Prime] (h : MayOperatorBarGrothLaws (X p)) :=
  picardLiftOver (pres p) (pres_monoidal p) (mayOperatorBarFirstProjection (X p))
    (mayOperatorBarSpectrumOverBase (X p) p h).left
    (mayOperatorBarSpectrumOverBase_coCartesian (X p) p h)
    (originalJ_nativeMay_vertexPredicate p h) (Over.w (mayOperatorBarSpectrumOverBase (X p) p h))

private theorem app_comp_over_eq {A B C : SSet.{1}} {f : A ⟶ B} {g : B ⟶ C} {k : A ⟶ C}
    (e : f ≫ g = k) (z : A _⦋0⦌) :
    g.app (op ⦋0⦌) (f.app (op ⦋0⦌) z) = k.app (op ⦋0⦌) z :=
  congrArg (fun P : A ⟶ C ↦ P.app (op ⦋0⦌) z) e

def sphereMayOperatorBarPicardVertex (p : ℕ) [Fact p.Prime] (h : MayOperatorBarGrothLaws (X p))
    (b : simplexCategoryOf (mayOperatorBar (X p)))
    (hb : (firstTag (mayOperatorBarTag (X p))).obj b = CoCart.pt 1) :
    InvertibleComponents.vertex (picardCoreProjection p) 1 := by
  let F := sphereMayOperatorBarPicardLift p h
  let z := ComposableArrows.mk₀ b
  refine ⟨F.left.app (op ⦋0⦌) z, ⟨SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌), ?_⟩⟩
  have e₀ : F.left ≫ picardCoreProjection p = mayOperatorBarFirstProjection (X p) := Over.w F
  have e := app_comp_over_eq e₀ z
  have et : (mayOperatorBarFirstProjection (X p)).app (op ⦋0⦌) z =
      ComposableArrows.mk₀ ((firstTag (mayOperatorBarTag (X p))).obj b) :=
    ComposableArrows.ext₀ rfl
  exact (e.trans (et.trans (congrArg ComposableArrows.mk₀ hb))).symm

theorem sphereMayOperatorBarPicardVertex_ambient (p : ℕ) [Fact p.Prime] (h : MayOperatorBarGrothLaws (X p))
    (b : simplexCategoryOf (mayOperatorBar (X p)))
    (hb : (firstTag (mayOperatorBarTag (X p))).obj b = CoCart.pt 1) :
    (InvertiblePresentation.inclusion (pres p) (pres_monoidal p)).app (op ⦋0⦌)
        (sphereMayOperatorBarPicardVertex p h b hb).val =
      (mayOperatorBarSpectrumOverBase (X p) p h).left.app (op ⦋0⦌) (ComposableArrows.mk₀ b) := by
  let F := sphereMayOperatorBarPicardLift p h
  have e : F.left ≫ InvertiblePresentation.inclusion (pres p) (pres_monoidal p) =
      (mayOperatorBarSpectrumOverBase (X p) p h).left :=
    picardLift_inclusion (pres p) (pres_monoidal p) _ _ _
  exact app_comp_over_eq e (ComposableArrows.mk₀ b)

end StableAdams.EvenPicardSpectrum.MayRectification
