module

public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.PowerOperator.Multiplicativity
public import StableAdams.AlgebraicTopology.SimplicialNerve.Prism.FreeChain.CubeParameter
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.SuspensionSpectrum.MappingSpace.Family
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.SequentialComparison.LeftAdjoint
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory CartesianMonoidalCategory Opposite Simplicial
open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.PtSSet StableAdams.SectionedFibrationClassification.SymSp
open StableAdams.SmashingLocalization

noncomputable section

namespace StableAdams.EvenPicardSpectrum.MayRectification

attribute [local instance] symSimplicial

variable {L M : SSet.{0}} {A B C : PtSSet.{0}}

private theorem familyPostEvaluation_comp (f : smash (plus.obj L) A ⟶ B)
    (g : smash (plus.obj L) B ⟶ C) :
    familyPostEvaluation (familyComp f g) =
      smashMap (𝟙 _) (cotensorPostAction f) ≫ familyPostEvaluation g := by
  apply NatTrans.ext
  apply funext
  intro U
  apply PointedSmash.hom_ext
  intro t x
  change (g.app U).toFun (PointedSmash.mk t
      ((f.app U).toFun (PointedSmash.mk t ((x.app U (𝟙 _)).toFun t)))) =
    (g.app U).toFun (PointedSmash.mk t
      (((((cotensorPostAction f).app U).toFun x).app U (𝟙 _)).toFun t))
  rw [cotensorPostAction_apply f U t x]

/-- Restricting the later family reads the first label before restricting
the cotensor to the later source vertex. -/
theorem familyPostEvaluation_sourceSplit (i : M ⟶ L)
    (f : smash (plus.obj L) A ⟶ B) (g : smash (plus.obj L) B ⟶ C) :
    smashMap (plus.map i) (𝟙 _) ≫ familyPostEvaluation (familyComp f g) =
      smashMap (𝟙 _) (cotensorPostAction f ≫ cotensorRestriction i B) ≫
        familyPostEvaluation (smashMap (plus.map i) (𝟙 _) ≫ g) := by
  rw [familyPostEvaluation_comp]
  exact NatTrans.ext (funext fun _ => PointedSmash.hom_ext fun _ _ => rfl)

/-- The same source split in the actual small spectrum enrichment. -/
theorem nativeSpectrumFamily_sourceSplit (i : M ⟶ L)
    (f : smash (plus.obj L) A ⟶ B) (g : smash (plus.obj L) B ⟶ C) :
    i ≫ nativeSpectrumFamily (familyPostEvaluation (familyComp f g)) =
      nativeSpectrumFamily (familyPostEvaluation (smashMap (plus.map i) (𝟙 _) ≫ g)) ≫
        ((SimplicialCategory.sHomFunctor SymmetricSpectrum).map
          ((Lfree 0).map (cotensorPostAction f ≫ cotensorRestriction i B)).op).app
            ((Lfree 0).obj C) :=
  (nativeSpectrumFamily_parameter i _).trans
    ((congrArg nativeSpectrumFamily (familyPostEvaluation_sourceSplit i f g)).trans
      (nativeSpectrumFamily_source (cotensorPostAction f ≫ cotensorRestriction i B)
        (familyPostEvaluation (smashMap (plus.map i) (𝟙 _) ≫ g))).symm)

section Thickening

variable {P : Type} [LinearOrder P] [Fintype P]
variable (F : Pᵒᵖ ⥤ SimplexCategory) (colour : P →o Fin 2)

private abbrev simplexAt (a : P) : SSet.{0} := SSet.stdSimplex.obj (F.obj (op a))

/-- The mixed coherent hom through its first target gap, including the
pointwise labels between its source and the crossing. -/
def mayCotensorLabelCrossing (a b : P)
    (f : smash (plus.obj (simplexAt F a)) A ⟶ C) :
    nerve (SimplicialThickening.Path a b) ⟶
      SimplicialCategory.sHom ((Lfree 0).obj (ptCotensor (simplexAt F a) A)) ((Lfree 0).obj C) :=
  mayCotensorPathParameter F colour a b ≫ nativeSpectrumFamily (familyPostEvaluation f)

end Thickening

end StableAdams.EvenPicardSpectrum.MayRectification
