module

public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.FundamentalGroup.RankOneEvaluation.SelfMapOfRealization
public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.PowerOperator.Restriction
import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.PowerOperator.IdentityFamily
import StableAdams.AlgebraicTopology.Spectra.Symmetric.SuspensionSpectrum.OrderedSmash.RightUnit
import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.PowerOperator.VertexEvaluation
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Simplicial Opposite Topology MonoidalCategory
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.PtSSet
open StableAdams.ConnectiveComplexKTheory.ContData
open StableAdams.SymmetricMonoidalLocalization.DerivedSymmetric StableAdams.SymmetricMonoidalLocalization.CentralMonoidal

noncomputable section

namespace StableAdams.EvenPicardSpectrum.MayRectification

variable (X : PtSSet.{1})
  [∀ U : SimplexCategoryᵒᵖ, Small.{0} ((toSSet.obj X).obj U)]

@[simp]
private theorem asCofSpectrumMap_comp {A B C : PtSSet.{0}} (f : A ⟶ B) (g : B ⟶ C) :
    asCofSpectrumMap (f ≫ g) = asCofSpectrumMap f ≫ asCofSpectrumMap g := by
  unfold asCofSpectrumMap
  rw [Functor.map_comp, Functor.map_comp]

@[reassoc]
private theorem orderedCotensorSingleton_fold {A B : PtSSet.{0}} (f : A ⟶ B) :
    smashMap f (𝟙 ptS0) ≫ rightUnitFold B = rightUnitFold A ≫ f := by
  apply NatTrans.ext
  funext U
  apply PointedSmash.hom_ext
  intro a b
  rcases (show ULift.{0} Bool from b) with ⟨b⟩
  cases b
  · exact ((f.app U).map_point).symm
  · rfl

private theorem cofibrantOrderedAction_evaluate {L : SSet.{0}} {A B : PtSSet.{0}}
    (F : smash (plus.obj L) (orderedTensor [A]) ⟶ A)
    (E : ptCotensor L A ⟶ B) (f : ptCotensor L A ⟶ B)
    (h : orderedAction F ≫ E = rightUnitFold (ptCotensor L A) ≫ f) :
    cofibrantOrderedAction F ≫ asCofSpectrumMap E =
      (ρ_ (asCofSpectrum (ptCotensor L A))).hom ≫ asCofSpectrumMap f := by
  let D := ptCotensor L A
  change ((orderedSpectrumIso [D]).hom ≫ asCofSpectrumMap (orderedAction F)) ≫
    asCofSpectrumMap E = _
  have hm : asCofSpectrumMap (orderedAction F) ≫ asCofSpectrumMap E =
      asCofSpectrumMap (rightUnitFold D) ≫ asCofSpectrumMap f :=
    (asCofSpectrumMap_comp _ _).symm.trans
      ((congrArg asCofSpectrumMap h).trans (asCofSpectrumMap_comp (rightUnitFold D) f))
  exact (Category.assoc _ _ _).trans ((congrArg ((orderedSpectrumIso [D]).hom ≫ ·) hm).trans
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ asCofSpectrumMap f) (orderedSpectrumIso_rightUnit D))))

set_option backward.isDefEq.respectTransparency false in
theorem nativeCofibrantOperator_singleton_terminal {n : ℕ} (a : SM X (n + 1)) :
    let A := PtTop.sing (commonRealPointed X n)
    let E := cotensorAtVertex (𝟙 ⦋0⦌) A
    maySingularPowerOperator X [n + 1] (ContinuousMap.const (simplexParameter 0) a) ≫
      asCofSpectrumMap E =
        (ρ_ (asCofSpectrum (ptCotensor (Δ[0] : SSet.{0}) A))).hom ≫
          asCofSpectrumMap (E ≫ PtTop.singMap (nativeConstantLabelAtPoint X a)) := by
  intro A E
  let B := ptCotensor (Δ[0] : SSet.{0}) A
  let u := PtTop.singMap (nativeConstantLabelAtPoint X a)
  let C := maySingularPowerFamily X (ContinuousMap.const (simplexParameter 0) a)
  let H := orderedAction (smashMap (𝟙 _) (maySingularPowerFold (smallPointed X) [n + 1]) ≫ C)
  have h := nativeOrderedAction_vertex (X := X) [n + 1]
    (ContinuousMap.const (simplexParameter 0) a) (𝟙 ⦋0⦌)
  change H ≫ E = smashMap E (𝟙 ptS0) ≫ maySingularPowerFold (smallPointed X) [n + 1] ≫ u at h
  rw [maySingularPowerFold_singleton] at h
  have h' : H ≫ E = rightUnitFold B ≫ E ≫ u := h.trans (orderedCotensorSingleton_fold_assoc E u)
  exact cofibrantOrderedAction_evaluate
    (smashMap (𝟙 _) (maySingularPowerFold (smallPointed X) [n + 1]) ≫ C) E (E ≫ u) h'


private theorem restrict_unitor {B C V : PtSSet.{0}} (f : B ⟶ C) (k : C ⟶ V) :
    (asCofSpectrumMap f ⊗ₘ 𝟙 (𝟙_ CofSp)) ≫
      (ρ_ (asCofSpectrum C)).hom ≫ asCofSpectrumMap k =
    (ρ_ (asCofSpectrum B)).hom ≫ asCofSpectrumMap (f ≫ k) := by
  rw [tensorHom_id, rightUnitor_naturality_assoc, asCofSpectrumMap_comp]

private theorem cotensorAtVertex_id_comp {q : ℕ} (v : ⦋0⦌ ⟶ ⦋q⦌) (A : PtSSet.{0}) :
    cotensorRestriction (SSet.stdSimplex.{0}.map v) A ≫ cotensorAtVertex (𝟙 ⦋0⦌) A =
      cotensorAtVertex v A := by
  unfold cotensorAtVertex
  rw [SSet.stdSimplex.{0}.map_id ⦋0⦌]
  have h : cotensorRestriction (𝟙 (Δ[0] : SSet.{0})) A = 𝟙 _ := by
    unfold cotensorRestriction
    rw [plus.{0}.map_id (Δ[0] : SSet.{0}), StableAdams.GammaSpaceHomotopyTheory.PointedTwoPathCone.PtCone.mapPre_id]
  rw [h, Category.id_comp]

theorem nativeCofibrantOperator_constant_restriction {k : ℕ}
    (a : SM X [k].sum) (v : ⦋0⦌ ⟶ ⦋1⦌) :
    let A := maySingularPower (smallPointed X) k
    maySingularPowerOperatorOfSimplex X v [k] (ContinuousMap.const (simplexParameter 1) a) =
      (asCofSpectrumMap (cotensorRestriction (SSet.stdSimplex.{0}.map v) A) ⊗ₘ 𝟙 (𝟙_ CofSp)) ≫
        maySingularPowerOperator X [k] (ContinuousMap.const (simplexParameter 0) a) := rfl

theorem singleton_edge_vertex_eval (A : PtSSet.{0}) (v : ⦋0⦌ ⟶ ⦋1⦌) (u : A ⟶ A)
    (op : orderedSpectrum [ptCotensor (Δ[0] : SSet.{0}) A] ⟶ asCofSpectrum (ptCotensor (Δ[0] : SSet.{0}) A))
    (h : op ≫ asCofSpectrumMap (cotensorAtVertex (𝟙 ⦋0⦌) A) =
      (ρ_ (asCofSpectrum (ptCotensor (Δ[0] : SSet.{0}) A))).hom ≫
        asCofSpectrumMap (cotensorAtVertex (𝟙 ⦋0⦌) A ≫ u)) :
    ((asCofSpectrumMap (cotensorRestriction (SSet.stdSimplex.{0}.map v) A) ⊗ₘ 𝟙 (𝟙_ CofSp)) ≫ op) ≫
      asCofSpectrumMap (cotensorAtVertex (𝟙 ⦋0⦌) A) =
    (ρ_ (asCofSpectrum (ptCotensor (Δ[1] : SSet.{0}) A))).hom ≫
      asCofSpectrumMap (cotensorAtVertex v A ≫ u) := by
  let f := cotensorRestriction (SSet.stdSimplex.{0}.map v) A
  let E := cotensorAtVertex (𝟙 ⦋0⦌) A
  let H := asCofSpectrumMap f ⊗ₘ 𝟙 (𝟙_ CofSp)
  refine (Category.assoc _ _ _).trans ((congrArg (H ≫ ·) h).trans ((restrict_unitor f (E ≫ u)).trans ?_))
  exact congrArg (fun k ↦ (ρ_ (asCofSpectrum (ptCotensor (Δ[1] : SSet.{0}) A))).hom ≫
    asCofSpectrumMap k) ((Category.assoc f E u).symm.trans (congrArg (· ≫ u) (cotensorAtVertex_id_comp v A)))

end StableAdams.EvenPicardSpectrum.MayRectification
