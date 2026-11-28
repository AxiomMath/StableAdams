module

public import StableAdams.AlgebraicTopology.SimplicialSet.Pointed.Cotensor.Basic
public import StableAdams.AlgebraicTopology.GammaSpace.PathCone.PointedKanCospan
import StableAdams.AlgebraicTopology.SimplicialSet.Nerve.StdSimplexAugmentation
import StableAdams.AlgebraicTopology.SimplicialSet.WeakHomotopyEquivalence.FiniteProduct
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Opposite Simplicial HomotopicalAlgebra
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.PtSSet
open StableAdams.GammaSpaceHomotopyTheory.PointedTwoPathCone.PtCone

noncomputable section

namespace StableAdams.EvenPicardSpectrum.MayRectification

universe u

attribute [local instance] KanQuillen.modelCategory

def cotensorRestriction {K L : SSet.{u}} (j : K ⟶ L) (A : PtSSet.{u}) :
    ptCotensor L A ⟶ ptCotensor K A :=
  PointedSimplicialSetModel.PointedModel.mapPre (plus.map j) A

theorem cotensorRestriction_weak {K L : SSet.{u}} (j : K ⟶ L) (A : PtSSet.{u})
    [SSet.KanComplex (toSSet.obj A)] (hj : SSetW.IsWeakEquivalence j) :
    SSetW.IsWeakEquivalence (toSSet.map (cotensorRestriction j A)) := by
  let : WeakEquivalence j := (KanQuillen.weakEquivalence_iff j).2 hj
  let : IsCofibrant K := by
    rw [isCofibrant_iff, SSet.modelCategoryQuillen.cofibration_iff]
    infer_instance
  let : IsCofibrant L := by
    rw [isCofibrant_iff, SSet.modelCategoryQuillen.cofibration_iff]
    infer_instance
  have h := PuncturedCellRetraction.SimplicialModelData.isWeakEquivalence_sHom_comap SimplicialModelFunctionComplex.sSetSimplicialModelData
    (toSSet.obj A) j
  rw [SimplicialModelFunctionComplex.sHomFunctor_map_app] at h
  apply SSetW.IsWeakEquivalence.of_comp_left (SSetW.isWeakEquivalence_of_isIso (plusIso K A).hom)
  exact (plusIso_nat j).symm ▸ (SSetW.isWeakEquivalence_of_isIso (plusIso L A).hom).comp h

theorem simplexOperator_weak {m n : SimplexCategory} (α : m ⟶ n) :
    SSetW.IsWeakEquivalence (SSet.stdSimplex.{u}.map α) := by
  open HammockColumnNormalization.DeltaComma in
  have h := isWeakEquivalence_augSu.{u} m
  have h' := isWeakEquivalence_augSu.{u} n
  exact SSetW.IsWeakEquivalence.of_comp_left h'
    ((((augU Su.{u}).naturality α).trans (Category.comp_id _)).symm ▸ h)

def cotensorAtVertex {n : ℕ} (v : ⦋0⦌ ⟶ ⦋n⦌) (A : PtSSet.{u}) :
    ptCotensor (Δ[n] : SSet.{u}) A ⟶ A :=
  cotensorRestriction (SSet.stdSimplex.map v) A ≫ (uIso A).hom

theorem cotensorAtVertex_weak {n : ℕ} (v : ⦋0⦌ ⟶ ⦋n⦌) (A : PtSSet.{u})
    [SSet.KanComplex (toSSet.obj A)] :
    SSetW.IsWeakEquivalence (toSSet.map (cotensorAtVertex v A)) := by
  rw [cotensorAtVertex, toSSet.map_comp]
  exact (cotensorRestriction_weak _ A (simplexOperator_weak v)).comp
    (SSetW.isWeakEquivalence_of_isIso _)

end StableAdams.EvenPicardSpectrum.MayRectification
