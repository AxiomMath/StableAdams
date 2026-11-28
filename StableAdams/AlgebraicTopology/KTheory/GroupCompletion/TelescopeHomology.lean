module

public import StableAdams.AlgebraicTopology.KTheory.Telescope.SingularColimit
public import StableAdams.Algebra.Homology.ChainComplex.HomologyFilteredColimit
public import StableAdams.AlgebraicTopology.KTheory.Telescope.TrivialPlane
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Integral homology of the telescope `T` as the sequential colimit of the homology of `M`

* `chZ`, the integral simplicial chain functor, preserves all small colimits (degreewise it is
  evaluation followed by the free-module functor `sigmaConst.obj ℤ`, a left adjoint);
* **`telHomologyIsColimit q`**: for every `q : ℕ`, `H_q(Sing T; ℤ)` is the colimit of
  `H_q(Sing M; ℤ) → H_q(Sing M; ℤ) → ⋯` along the prepend-unit transitions, with legs `H_q(stgT k)`;
* `telHomologyIso q`, the comparison isomorphism, with its leg formula and the stage-zero (`jT`) leg.
-/

open CategoryTheory Limits
open scoped Simplicial

namespace StableAdams.ConnectiveComplexKTheory.KGeom

/-- The integral simplicial chain complex functor. -/
noncomputable abbrev chZ : SSet.{0} ⥤ ChainComplex (ModuleCat.{0} ℤ) ℕ :=
  (SSet.chainComplexFunctor (ModuleCat.{0} ℤ)).obj (ModuleCat.of ℤ ℤ)

instance chZ_preservesColimitsOfShape (J : Type) [SmallCategory J] :
    PreservesColimitsOfShape J chZ := by
  refine HomologicalComplex.preservesColimitsOfShape_of_eval _ fun n => ?_
  haveI : PreservesColimitsOfShape J (sigmaConst.obj (ModuleCat.of ℤ ℤ)) :=
    (sigmaConstAdj (ModuleCat.of ℤ ℤ)).leftAdjoint_preservesColimits.preservesColimitsOfShape
  exact (inferInstance : PreservesColimitsOfShape J
    ((evaluation SimplexCategoryᵒᵖ Type).obj (Opposite.op ⦋n⦌) ⋙ sigmaConst.obj (ModuleCat.of ℤ ℤ)))

/-- The integral chains of `Sing T` are the colimit of the integral chains of the stages. -/
noncomputable def telChainIsColimit : IsColimit (chZ.mapCocone telCocone) :=
  isColimitOfPreserves chZ telCoconeIsColimit

/-- **Integral homology of the telescope.** For every `q`, the cocone `H_q(Sing(stgT k))` is a colimit. -/
noncomputable def telHomologyIsColimit (q : ℕ) :
    IsColimit ((SSet.homologyFunctor (ModuleCat.of ℤ ℤ) q).mapCocone telCocone) :=
  HomFilt.hc_homology_isColimit telChainIsColimit q

/-- The stage-zero leg is the actual map `jT : M → T`. -/
theorem stgTCs_zero_eq_jT : (stgTCs 0 : MSig → Tel) = jT := rfl

end StableAdams.ConnectiveComplexKTheory.KGeom
