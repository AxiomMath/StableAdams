module

public import StableAdams.AlgebraicTopology.GammaSpace.ParallelEdgeLoopClass.HomotopyComp
import StableAdams.AlgebraicTopology.Picard.FundamentalGroup.PrismConjugation
import StableAdams.AlgebraicTopology.Quasicategory.Equivalence.ArrowObjectOpposite
import StableAdams.AlgebraicTopology.Quasicategory.MappingSpace.LeftKanComplex
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Simplicial Opposite StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.QCat StableAdams.GammaSpaceHomotopyTheory
open StableAdams.GammaSpaceHomotopyTheory.RealizationPiZero StableAdams.PicardFundamentalGroup

universe u

noncomputable section

namespace StableAdams.EvenPicardSpectrum.MayRectification

private theorem kanParallel_compStruct {K : SSet.{u}} [K.KanComplex]
    {a b : K _⦋0⦌} (e₀ e₁ : K.Edge a b) : ∃ l : K.Edge b b, Nonempty (e₀.CompStruct l e₁) := by
  let f := SSet.yonedaEquiv.symm e₀.edge
  let g := SSet.yonedaEquiv.symm e₁.edge
  have hs : SSet.stdSimplex.δ 1 ≫ f = SSet.stdSimplex.δ 1 ≫ g := by
    apply SSet.yonedaEquiv.injective
    rw [← Core.face_of_map, ← Core.face_of_map]
    change K.δ 1 (SSet.yonedaEquiv (SSet.yonedaEquiv.symm e₀.edge)) =
      K.δ 1 (SSet.yonedaEquiv (SSet.yonedaEquiv.symm e₁.edge))
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, e₀.src_eq, e₁.src_eq]
  obtain ⟨σ, h₂, h₁⟩ := KanCx.exists_fill₂₀ f g hs
  let s := SSet.yonedaEquiv σ
  have he₂ : K.δ 2 s = e₀.edge :=
    (Core.face_of_map 2 σ).trans ((congrArg SSet.yonedaEquiv h₂).trans (Equiv.apply_symm_apply _ _))
  have he₁ : K.δ 1 s = e₁.edge :=
    (Core.face_of_map 1 σ).trans ((congrArg SSet.yonedaEquiv h₁).trans (Equiv.apply_symm_apply _ _))
  have ls : K.δ 1 (K.δ 0 s) = b := by
    have same : K.δ 1 (K.δ 0 s) = K.δ 0 (K.δ 2 s) :=
      map_map_congr s _ _ _ _ (by ext i : 3; fin_cases i; rfl)
    exact same.trans ((congrArg (K.δ 0) he₂).trans e₀.tgt_eq)
  have lt : K.δ 0 (K.δ 0 s) = b := by
    have same : K.δ 0 (K.δ 0 s) = K.δ 0 (K.δ 1 s) :=
      map_map_congr s _ _ _ _ (by ext i : 3; fin_cases i; rfl)
    exact same.trans ((congrArg (K.δ 0) he₁).trans e₁.tgt_eq)
  exact ⟨SSet.Edge.mk (K.δ 0 s) ls lt, ⟨SSet.Edge.CompStruct.mk s he₂ rfl he₁⟩⟩

/-- The initial arm of a parallel-edge cut in a Kan complex has invertible
class after any simplicial map to a quasicategory. -/
theorem isIso_cls_kanEdge_map {K L : SSet.{u}} [K.KanComplex] [L.Quasicategory]
    (F : K ⟶ L) {a b : K _⦋0⦌} (e : K.Edge a b) : IsIso (cls (e.map F)) := by
  apply isEquivEdge_map F
  exact (isEquivEdge_congr (SSet.Edge.mk' e.edge) e rfl).1 (Core.isEquivEdge_kan e.edge)

/-- An actual triangle represents the realized positive cut. Its image
is the inverse class of the initial arm followed by the terminal arm. -/
theorem positiveEdgeCut_kan_readout {K L : SSet.{u}} [K.KanComplex] [L.Quasicategory]
    (F : K ⟶ L) {a b : K _⦋0⦌} (e₀ e₁ : K.Edge a b) :
    letI := isIso_cls_kanEdge_map F e₀
    ∃ l : K.Edge b b,
      FundamentalGroup.fromPath ⟦positiveEdgeCut e₀ e₁⟧ =
        FundamentalGroup.fromPath ⟦realizedEdge l⟧ ∧
      cls (l.map F) = inv (cls (e₀.map F)) ≫ cls (e₁.map F) := by
  obtain ⟨l, ⟨tri⟩⟩ := kanParallel_compStruct e₀ e₁
  have image := (tri_iff (e₀.map F) (l.map F) (e₁.map F)).1 ⟨tri.map F⟩
  refine ⟨l, positiveEdgeCut_class_of_comp e₀ e₁ l ((tri_iff e₀ l e₁).1 ⟨tri⟩), ?_⟩
  rw [← image, IsIso.inv_hom_id_assoc]

/-- The same cut represented in the left mapping object at its target. -/
theorem positiveEdgeCut_kan_lmap_readout {K L : SSet.{u}} [K.KanComplex] [L.Quasicategory]
    (F : K ⟶ L) {a b : K _⦋0⦌} (e₀ e₁ : K.Edge a b) :
    letI := isIso_cls_kanEdge_map F e₀
    ∃ σ : (Core.LMap b b) _⦋0⦌,
      FundamentalGroup.fromPath ⟦positiveEdgeCut e₀ e₁⟧ = edgeLoop b σ ∧
      cls ((cutLoopEdge σ).map F) = inv (cls (e₀.map F)) ≫ cls (e₁.map F) := by
  obtain ⟨l, hReal, hCls⟩ := positiveEdgeCut_kan_readout F e₀ e₁
  let σ : (Core.LMap b b) _⦋0⦌ := ⟨l.edge, by
    change K.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op l.edge = b
    rw [← δ_one_eq_const]
    exact l.src_eq,
      l.tgt_eq.trans (const_zero_zero b).symm⟩
  have hEdge : cutLoopEdge σ = l := by cases l; rfl
  refine ⟨σ, hReal.trans ?_, ?_⟩
  · rw [← hEdge]
    rfl
  · rw [hEdge]
    exact hCls

end StableAdams.EvenPicardSpectrum.MayRectification
