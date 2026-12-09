module

public import StableAdams.AlgebraicTopology.SimplicialNerve.EndomorphismBar.ClassifyingMap
public import StableAdams.AlgebraicTopology.Quasicategory.MappingSpace.ParameterFamily
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite
open StableAdams.SectionedFibrationClassification.StrPrism StableAdams.SectionedFibrationClassification.MappingSpace SSet

noncomputable section

namespace StableAdams.PLocalStableAdamsConjecture.CoherentEndBar

universe u

variable {O : Type u} [EnrichedCategory SSet.{u} O] (Y : O)

/-- The sole vertex of the diagonal endomorphism bar. -/
def endBarVertex : (endBar Y) _⦋0⦌ := fun i => Fin.elim0 i

/-- Both ends of the coherent bar suspension are constant at the bar vertex. -/
theorem endSusp_ends (i : Fin 2) :
    StableAdams.SectionedFibrationClassification.CylinderEndpointInclusion.ιv (AStr (cst Y 1)) i ≫ endSusp Y = SSet.const (endBarVertex Y) := by
  apply NatTrans.ext (funext fun U => ConcreteCategory.hom_ext _ _ fun a => ?_)
  let n := U.unop.len
  let f := SimplexCategory.const ⦋n⦌ ⦋0⦌ 0
  let g := SimplexCategory.const ⦋0⦌ ⦋1⦌ i
  change (ABlock (cst Y 1) (f ≫ g)).app (op ⦋n⦌) a =
    (ABlock (cst Y 0) f).app (op ⦋n⦌)
      ((AStr (cst Y 0)).map f.op (endBarVertex Y))
  have h := congrArg (fun F => F.app (op ⦋n⦌) a) (ABlock_comp (cst Y 1) g f)
  refine h.symm.trans ?_
  apply congrArg ((ABlock (cst Y 0) f).app (op ⦋n⦌))
  funext t
  exact Fin.elim0 t

/-- The adjoint of the coherent suspension into the full mapping fibre
after a chosen map out of the diagonal bar. Taking a Kan replacement
here gives the derived mapping fibre. -/
def endSuspAdj {N : SSet.{u}} (j : endBar Y ⟶ N) :
    AStr (cst Y 1) ⟶ FMap (j.app (op ⦋0⦌) (endBarVertex Y)) (j.app (op ⦋0⦌) (endBarVertex Y)) :=
  StableAdams.SectionedFibrationClassification.MappingSpaceParameterFamily.fmOf (endSusp Y ≫ j)
    (by rw [← Category.assoc, endSusp_ends, SSet.const_comp])
    (by rw [← Category.assoc, endSusp_ends, SSet.const_comp])

theorem endSuspAdj_app {N : SSet.{u}} (j : endBar Y ⟶ N) {U : SimplexCategoryᵒᵖ}
    (a : (AStr (cst Y 1)).obj U) :
    ((endSuspAdj Y j).app U a).1 = (SSet.yonedaEquiv.symm a ▷ Δ[1]) ≫ endSusp Y ≫ j :=
  rfl

end StableAdams.PLocalStableAdamsConjecture.CoherentEndBar
