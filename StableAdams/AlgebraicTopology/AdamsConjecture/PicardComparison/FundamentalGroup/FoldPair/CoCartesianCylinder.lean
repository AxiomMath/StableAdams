module

public import StableAdams.AlgebraicTopology.Picard.DegreeFiber.RelativeCoreLift
import StableAdams.AlgebraicTopology.Quasicategory.MappingSpace.LoopEdge.FamilyConjugation
import StableAdams.AlgebraicTopology.Quasicategory.Cocartesian.LeftFibration
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
open StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.PrefixSlice StableAdams.PicardGammaSpace StableAdams.PicardFundamentalGroup

noncomputable section

namespace StableAdams.EvenPicardSpectrum.MayRectification

variable {K E : SSet.{1}} (q : E ⟶ CoCart.NFin.{1})
    (hq : CoCart.IsSymMonPresentation q)
    (H : K ⊗ Δ[1] ⟶ E)
    (hCart : ∀ e : (Δ[1] : SSet.{1}) ⟶ K ⊗ Δ[1], IsCoCartesian q (e ≫ H))

set_option maxHeartbeats 1000000 in
private theorem relative_cylinder_line
    (hV : ∀ x : K _⦋0⦌, vertexPredicate q hq
      ((CoCart.vI K 0 ≫ relativeLift q H hCart).app _ x))
    (x : K _⦋0⦌) :
    vertexPredicate q hq ((CoCart.vI K 1 ≫ relativeLift q H hCart).app _ x) := by
  let R := relativeLift q H hCart
  let c := SSet.yonedaEquiv.symm (vEdge R x)
  let q' := InvertiblePresentation.coreProjection q
  let hl := InvertiblePresentation.core_left q hq
  let hm := InvertiblePresentation.core_monoidal q hq
  have hC : IsCoCartesian q' c := CoCart.leftFibration_isCoCartesian q' hl c
  have h₀ : (RelativeCore.relativeCore q : SSet.{1}).δ 1 (SSet.yonedaEquiv c) =
      (CoCart.vI K 0 ≫ R).app _ x := by
    change (RelativeCore.relativeCore q : SSet.{1}).map (SimplexCategory.δ (1 : Fin 2)).op
      (SSet.yonedaEquiv (SSet.yonedaEquiv.symm (vEdge R x))) = _
    rw [Equiv.apply_symm_apply, δ_one_eq_const]
    exact vEdge_vtx R x 0
  have h₁ : (RelativeCore.relativeCore q : SSet.{1}).δ 0 (SSet.yonedaEquiv c) =
      (CoCart.vI K 1 ≫ R).app _ x := by
    change (RelativeCore.relativeCore q : SSet.{1}).map (SimplexCategory.δ (0 : Fin 2)).op
      (SSet.yonedaEquiv (SSet.yonedaEquiv.symm (vEdge R x))) = _
    have hd : (SimplexCategory.δ (0 : Fin 2) : ⦋0⦌ ⟶ ⦋1⦌) =
        SimplexCategory.const ⦋0⦌ ⦋1⦌ 1 := by
      ext i : 3
      obtain rfl := Fin.fin_one_eq_zero i
      rfl
    rw [Equiv.apply_symm_apply, hd]
    exact vEdge_vtx R x 1
  have h := InvertibleRestriction.predicate_transport q' hl hm c hC
    (by rw [h₀]; exact hV x)
  exact h₁ ▸ h

set_option maxHeartbeats 1000000 in
theorem retained_cylinder_vertices
    (hV : ∀ x : K _⦋0⦌, vertexPredicate q hq
      ((CoCart.vI K 0 ≫ relativeLift q H hCart).app _ x))
    (z : (K ⊗ (Δ[1] : SSet.{1})) _⦋0⦌) :
    vertexPredicate q hq ((relativeLift q H hCart).app _ z) := by
  obtain ⟨x, t⟩ := z
  let i := (SSet.stdSimplex.objEquiv t).toOrderHom 0
  have ht : (CoCart.vI K i).app _ x = (x, t) := by
    rw [vI_app]
    refine Prod.ext rfl (SSet.stdSimplex.objEquiv.injective ?_)
    rw [Equiv.apply_symm_apply]
    ext j : 3
    obtain rfl := Fin.fin_one_eq_zero j
    rfl
  have retain (v : Fin 2) : vertexPredicate q hq
      ((CoCart.vI K v ≫ relativeLift q H hCart).app _ x) := by
    fin_cases v
    · exact hV x
    · exact relative_cylinder_line q hq H hCart hV x
  exact ht ▸ retain i

end StableAdams.EvenPicardSpectrum.MayRectification
