module

public import StableAdams.AlgebraicTopology.GammaSpace.SegalSpectrum.RealizedStructureMap
import StableAdams.AlgebraicTopology.KTheory.BottPeriodicity.BottMap.RealizedClutchingSquare
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The ends of the cylinder `K ⊗ Δ¹` under realization

For a simplicial set `K`:

* `inclV i : K ⟶ K ⊗ Δ¹`, the end of the cylinder at the vertex `i`;
* `real_vertexK`: the realization of the constant map `K ⟶ Δ¹` at the vertex `i` sends every point
  to the realized vertex `v_i`;
* **`cgwh_inclV`**: `cgwh⁻¹(x, v_i) = |inclV i| x`, where `cgwh` is the product homeomorphism
  `cgwhProductHomeo` of the realization.
-/

noncomputable section

open CategoryTheory MonoidalCategory Simplicial StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.ProdSimplex StableAdams.GammaSpaceHomotopyTheory.RealizationPiZero StableAdams.GammaSpaceHomotopyTheory.PtSSet StableAdams.GammaSpaceHomotopyTheory.Spectrum
open scoped unitInterval

namespace StableAdams.ArithmeticFractureSquare.ClassicalAdams.FrSum

variable {K : SSet.{0}}

/-- The end of the cylinder at a vertex. -/
def inclV (i : Fin 2) : K ⟶ K ⊗ Δ[1] :=
  CartesianMonoidalCategory.lift (𝟙 K) (toStdZero K ≫ CircleQuotient.vertex i)

theorem real_vertexK (i : Fin 2) (x : SSet.toTop.obj K) :
    SSet.toTop.map (toStdZero K ≫ CircleQuotient.vertex i) x =
      simplex ((CircleQuotient.vertex.{0} i).app _ (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌)))
        (default : stdSimplex ℝ (Fin 1)) := by
  rw [CategoryTheory.Functor.map_comp, ConcreteCategory.comp_apply,
    StableAdams.ArithmeticFractureSquare.ClassicalAdams.BottSq.pt0_eq (SSet.toTop.map (toStdZero K) x)
      (simplex (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌)) default), simplex_naturality]

/-- **The realized product with a vertex is the end of the cylinder.** -/
theorem cgwh_inclV (i : Fin 2) (x : SSet.toTop.obj K) :
    (cgwhProductHomeo K (Δ[1] : SSet.{0})).symm (show KSpace (_ × _) from
      (x, simplex ((CircleQuotient.vertex.{0} i).app _ (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌)))
        (default : stdSimplex ℝ (Fin 1)))) = SSet.toTop.map (inclV i) x := by
  rw [Homeomorph.symm_apply_eq]
  refine Eq.symm ((cgwhProductHomeo_apply _ _ _).trans (Prod.ext ?_ ?_))
  · change SSet.toTop.map (CartesianMonoidalCategory.fst _ _) (SSet.toTop.map (inclV i) x) = x
    rw [← ConcreteCategory.comp_apply, ← CategoryTheory.Functor.map_comp, inclV,
      CartesianMonoidalCategory.lift_fst, CategoryTheory.Functor.map_id]
    rfl
  · change SSet.toTop.map (CartesianMonoidalCategory.snd _ _) (SSet.toTop.map (inclV i) x) = _
    rw [← ConcreteCategory.comp_apply, ← CategoryTheory.Functor.map_comp, inclV,
      CartesianMonoidalCategory.lift_snd, real_vertexK]

variable [UCompactlyGeneratedSpace.{0} (I × SSet.toTop.obj K)]

end StableAdams.ArithmeticFractureSquare.ClassicalAdams.FrSum
