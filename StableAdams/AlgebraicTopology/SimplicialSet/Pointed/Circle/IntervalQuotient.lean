module

public import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.MappingSpace.Whitehead
import StableAdams.AlgebraicTopology.SimplicialSet.Pointed.Circle.IntervalEndpoint
import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.MappingSpace.ProjectiveCornerMap
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Limits MonoidalCategory Opposite Simplicial
attribute [-instance] CategoryTheory.catToReflQuiver
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace StableAdams.PointedCircleIntervalQuotient
open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymSp StableAdams.SectionedFibrationClassification.SymStab

abbrev pointedZero : PointedSSet.{0} := Under.mk (𝟙 (Δ[0] : SSet.{0}))

def pointedToZero (X : PointedSSet.{0}) : X ⟶ pointedZero :=
  Under.homMk (SSet.stdSimplex.isTerminalObj₀.from X.right)
    (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)

def pointedFromZero (X : PointedSSet.{0}) : pointedZero ⟶ X :=
  Under.homMk X.hom (Category.id_comp _)

theorem pointedZero_isZero : IsZero pointedZero where
  unique_to X := ⟨{
    default := pointedFromZero X
    uniq f := by
      apply Under.UnderMorphism.ext
      exact (Category.id_comp f.right).symm.trans (Under.w f) }⟩
  unique_from X := ⟨{
    default := pointedToZero X
    uniq f := Under.UnderMorphism.ext (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) }⟩

def intervalCircleQuotient : Iplus ⟶ PointedSSet.circle :=
  Under.homMk (coprod.desc PointedSSet.circle.hom
    StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra.SSet.S1.quotient) (coprod.inl_desc _ _)

theorem intervalCircleQuotient_inr :
    (coprod.inr : (Δ[1] : SSet.{0}) ⟶ Δ[0] ⨿ Δ[1]) ≫
      intervalCircleQuotient.right = StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra.SSet.S1.quotient :=
  coprod.inr_desc _ _

theorem vI_circleQuotient (i : Fin 2) :
    vI i ≫ StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra.SSet.S1.quotient = PointedSSet.circle.hom := by
  fin_cases i
  · exact (congrArg (fun a => a ≫ StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra.SSet.S1.quotient) vI_zero).trans
      (StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra.SSet.S1.δ_quotient 1)
  · exact (congrArg (fun a => a ≫ StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra.SSet.S1.quotient) vI_one).trans
      (StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra.SSet.S1.δ_quotient 0)

theorem intervalCircleQuotient_endpoint (i : Fin 2) :
    endpt i ≫ intervalCircleQuotient =
      pointedToZero (𝟙_ PointedSSet.{0}) ≫ pointedFromZero PointedSSet.circle := by
  apply unit_hom_ext
  rw [unitVal_endpt_comp]
  have h := congrArg (fun a : (Δ[0] : SSet.{0}) ⟶ PointedSSet.circle.right =>
    a.app (op ⦋0⦌) (SSet.stdSimplex.const 0 0 _)) (vI_circleQuotient i)
  have e := congrArg (fun a : (Δ[1] : SSet.{0}) ⟶ PointedSSet.circle.right =>
    a.app (op ⦋0⦌) (SSet.stdSimplex.const 1 i _)) intervalCircleQuotient_inr
  exact e.trans h

end StableAdams.PointedCircleIntervalQuotient
