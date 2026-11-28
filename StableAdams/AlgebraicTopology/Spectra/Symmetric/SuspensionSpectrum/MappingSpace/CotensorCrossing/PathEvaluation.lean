module

public import StableAdams.AlgebraicTopology.SimplicialNerve.Prism.FreeChain.CubeParameter
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.SuspensionSpectrum.MappingSpace.Family
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.SequentialComparison.LeftAdjoint
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite Simplicial
open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.GammaSpaceHomotopyTheory StableAdams.SectionedFibrationClassification.SymSp
open StableAdams.SmashingLocalization

noncomputable section

namespace StableAdams.EvenPicardSpectrum.MayRectification

attribute [local instance] symSimplicial

variable {P : Type} [LinearOrder P] [Fintype P]
variable (F : Pᵒᵖ ⥤ SimplexCategory) (colour : P →o Fin 2) (A : PtSSet.{0})

/-- The native suspension-spectrum evaluation of the cotensor at the
parameter selected by a mixed coherent hom. -/
def mayCotensorPathEvaluation (a b : P) :
    nerve (SimplicialThickening.Path a b) ⟶
      SimplicialCategory.sHom
        ((Lfree 0).obj (ptCotensor (SSet.stdSimplex.obj (F.obj (op a))) A))
        ((Lfree 0).obj A) :=
  mayCotensorPathParameter F colour a b ≫
    nativeSpectrumCotensorEvaluation (SSet.stdSimplex.obj (F.obj (op a))) A

theorem mayCotensorPathEvaluation_thickening {Q : Type} [LinearOrder Q] [Fintype Q]
    (α : Q →o P) {a b : Q} (hab : a ≤ b) (hb : colour (α b) ≠ 0) :
    (SimplicialThickening.functor α).map ⟨a⟩ ⟨b⟩ ≫
        mayCotensorPathEvaluation F colour A (α a) (α b) =
      mayCotensorPathEvaluation (α.monotone.functor.op ⋙ F) (colour.comp α) A a b := by
  let reindex : nerve (SimplicialThickening.Path a b) ⟶
      nerve (SimplicialThickening.Path (α a) (α b)) :=
    (SimplicialThickening.functor α).map ⟨a⟩ ⟨b⟩
  let evaluate := nativeSpectrumCotensorEvaluation (SSet.stdSimplex.obj (F.obj (op (α a)))) A
  change reindex ≫ mayCotensorPathParameter F colour (α a) (α b) ≫ evaluate =
    mayCotensorPathParameter (α.monotone.functor.op ⋙ F) (colour.comp α) a b ≫ evaluate
  rw [← Category.assoc]
  exact congrArg (· ≫ evaluate) (mayCotensorPathParameter_thickening F colour α hab hb)

theorem mayCotensorPathEvaluation_comp_one {a c b : P} (hac : a < c) (hcb : c ≤ b)
    (hc : colour c ≠ 0) :
    EnrichedCategory.comp (V := SSet.{0}) (C := SimplicialThickening P) ⟨a⟩ ⟨c⟩ ⟨b⟩ ≫
        mayCotensorPathEvaluation F colour A a b =
      fst _ _ ≫ mayCotensorPathEvaluation F colour A a c := by
  unfold mayCotensorPathEvaluation
  rw [← Category.assoc, mayCotensorPathParameter_comp_one F colour hac hcb hc, Category.assoc]

end StableAdams.EvenPicardSpectrum.MayRectification
