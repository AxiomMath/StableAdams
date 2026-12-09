module

public import StableAdams.AlgebraicTopology.Spectra.Symmetric.SuspensionSpectrum.MappingSpace.CotensorCrossing.CrossingHom
public import StableAdams.AlgebraicTopology.Completion.ModP.EilenbergMacLane.Torsion
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The vertical mark of the mixed coherent hom

Kitchloo, proof of Theorem 5.12. For a
two-object chain with the identity colouring, the crossing hom from `0` to `1` with the
parameter-ignoring family is the constant enriched evaluation of the cotensor at the first vertex
of the starting simplex.
-/

open CategoryTheory CartesianMonoidalCategory Opposite Simplicial
open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.PtSSet StableAdams.SectionedFibrationClassification.SymSp
open StableAdams.SmashingLocalization

noncomputable section

namespace StableAdams.EvenPicardSpectrum.MayRectification

attribute [local instance] symSimplicial

/-- Evaluating a cotensor point at the parameter and ignoring the parameter in the family is the
cotensor evaluation family. -/
theorem familyPostEvaluation_ignoreFamilyParameter (L : SSet.{0}) (A : PtSSet.{0}) :
    familyPostEvaluation (ignoreFamilyParameter L A) = cotensorEvaluationFamily L A :=
  NatTrans.ext (funext fun U => PointedSmash.hom_ext fun t x => by
    cases t with
    | none =>
      erw [PointedSmash.mk_point_left]
      exact ((familyPostEvaluation (ignoreFamilyParameter L A)).app U).map_point.trans
        ((cotensorEvaluationFamily L A).app U).map_point.symm
    | some _ => rfl)

variable (F : (Fin 2)ᵒᵖ ⥤ SimplexCategory)

/-- With nothing strictly between `0` and `1`, the path parameter is constant at the first vertex. -/
theorem mayCotensorPathParameter_zero_one :
    mayCotensorPathParameter F (OrderHom.id : Fin 2 →o Fin 2) 0 1 =
      toUnit _ ≫ (SSet.stdSimplex.isTerminalObj₀.from _ ≫ SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ (F.obj (op 0)) 0)) := by
  have hcut : ∀ S : Finset (Fin 2),
      mayCotensorLastSourceCut (OrderHom.id : Fin 2 →o Fin 2) 0 S = 0 := fun S => by
    rcases (mayCotensorLastSourceCut_spec (OrderHom.id : Fin 2 →o Fin 2) 0 S).1 with h | ⟨_, h⟩
    · exact h
    · exact h
  have hv : ∀ c : Set.Ici (0 : Fin 2), c.val = 0 → mayCotensorFirstVertexOrderHom F 0 c = 0 := by
    rintro ⟨c, hc⟩ rfl
    exact mayCotensorFirstVertex_start F 0
  apply NatTrans.ext; funext U; ext x
  apply SSet.stdSimplex.objEquiv.injective
  ext i
  unfold mayCotensorPathParameter mayCotensorCubeParameter
  change ((mayCotensorMixedParameter (OrderHom.id : Fin 2 →o Fin 2) F 0 _).toOrderHom i : ℕ) = _
  unfold mayCotensorMixedParameter mayCotensorCutParameter
  refine (congrArg Fin.val (hv _ (hcut (mayCotensorCubeSelections
    (((StableAdams.SectionedFibrationClassification.CubeNerve.toCube (0 : Fin 2) 1).app U).hom'.toFun x) i)))).trans ?_
  rfl

set_option maxHeartbeats 1200000 in
/-- **The vertical mark of the mixed coherent hom.** For a two-object chain with the identity
colouring, the crossing hom from `0` to `1` with the parameter-ignoring family is the constant
enriched cotensor evaluation at the first vertex of the starting simplex. -/
theorem MayCotensorLabelCrossing.mayCotensorLabelCrossing_of_one_atVertical (A : PtSSet.{0}) :
    mayCotensorLabelCrossing F (OrderHom.id : Fin 2 →o Fin 2) 0 1
        (ignoreFamilyParameter (SSet.stdSimplex.obj (F.obj (op 0))) A) =
      toUnit _ ≫ eHomEquiv SSet.{0}
        ((Lfree 0).map (cotensorAtVertex (SimplexCategory.const ⦋0⦌ (F.obj (op 0)) 0) A)) := by
  unfold mayCotensorLabelCrossing
  rw [mayCotensorPathParameter_zero_one, familyPostEvaluation_ignoreFamilyParameter, Category.assoc]
  refine congrArg (toUnit _ ≫ ·) ?_
  refine Eq.trans ?_ (nativeSpectrumCotensorEvaluation_vertex (SimplexCategory.const ⦋0⦌ (F.obj (op 0)) 0) A)
  exact congrArg (· ≫ nativeSpectrumFamily (cotensorEvaluationFamily (SSet.stdSimplex.obj (F.obj (op 0))) A))
    (congrArg (· ≫ SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ (F.obj (op 0)) 0))
      (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _))

end StableAdams.EvenPicardSpectrum.MayRectification
