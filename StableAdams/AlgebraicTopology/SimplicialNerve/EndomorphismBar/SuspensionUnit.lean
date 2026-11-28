module

public import StableAdams.AlgebraicTopology.SimplicialNerve.EndomorphismBar.SuspensionAdjoint
import StableAdams.AlgebraicTopology.GammaSpace.FinitePointedSet.Basic
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory MonoidalCategory Simplicial Opposite SSet
open StableAdams.SectionedFibrationClassification.StrPrism StableAdams.SectionedFibrationClassification.Binerve

noncomputable section

namespace StableAdams.PLocalStableAdamsConjecture.CoherentEndBar

universe u

variable {O : Type u} [EnrichedCategory SSet.{u} O] (Y : O)

/-- The unit element of the one-arrow parameter space. -/
def endUnitString : (AStr (cst Y 1)) _⦋0⦌ := fun _ => lid 0 Y

private abbrev toZero (r : ℕ) := SimplexCategory.const ⦋r⦌ ⦋0⦌ 0

private def emptyString (U : SimplexCategoryᵒᵖ) : (AStr (cst Y 0)).obj U :=
  fun i => Fin.elim0 i

private theorem endUnitString_const (U : SimplexCategoryᵒᵖ) (t : (Δ[0] : SSet.{u}).obj U) :
    (SSet.const (endUnitString Y)).app U t =
      (ABlock (cst Y 0) (toZero 1)).app U (emptyString Y U) := by
  funext i
  let z : Lvl O U.unop.len := ⟨Y⟩
  let g := strChain (cst Y 0) (emptyString Y U)
  let h := homOfLE ((toZero 1).toOrderHom.monotone (Fin.castSucc_le_succ i))
  change (Hm Y Y).map (toZero U.unop.len).op (lid 0 Y) = g.map h
  have first := (NatTrans.naturality_apply (eId SSet.{u} Y) (toZero U.unop.len).op PUnit.unit).symm
  have eh : h = 𝟙 (0 : Fin 1) := Subsingleton.elim _ _
  have last : g.map h = 𝟙 z :=
    (congrArg (g.map (X := (0 : Fin 1)) (Y := 0)) eh).trans (g.map_id _)
  exact first.trans last.symm

/-- The unit label gives the constant suspension family. -/
theorem endSusp_unit :
    ((SSet.const (endUnitString Y) : (Δ[0] : SSet.{u}) ⟶ AStr (cst Y 1)) ▷ Δ[1]) ≫
      endSusp Y = SSet.const (endBarVertex Y) := by
  refine NatTrans.ext (funext fun U => ConcreteCategory.hom_ext _ _ fun ⟨t, v⟩ => ?_)
  let n := U.unop.len
  let θ := stdSimplex.objEquiv v
  change (ABlock (cst Y 1) θ).app U ((SSet.const (endUnitString Y)).app U t) =
    (endBar Y).map (toZero n).op (endBarVertex Y)
  rw [endUnitString_const]
  have h := congrArg (fun F => F.app U (emptyString Y U)) (ABlock_comp (cst Y 0) (toZero 1) θ)
  refine h.trans ?_
  have he : θ ≫ toZero 1 = toZero n := SimplexCategory.eq_const_to_zero _
  change (ABlock (cst Y 0) (θ ≫ toZero 1)).app U (emptyString Y U) =
    (ABlock (cst Y 0) (toZero n)).app U ((AStr (cst Y 0)).map (toZero n).op (endBarVertex Y))
  rw [he]
  apply congrArg ((ABlock (cst Y 0) (toZero n)).app U)
  funext i
  exact Fin.elim0 i

theorem endSuspAdj_unit {N : SSet.{u}} (j : endBar Y ⟶ N) :
    ((endSuspAdj Y j).app (op ⦋0⦌) (endUnitString Y)).1 =
      SSet.const (j.app (op ⦋0⦌) (endBarVertex Y)) := by
  rw [endSuspAdj_app, SSet.yonedaEquiv_symm_zero, ← Category.assoc, endSusp_unit, SSet.const_comp]

end StableAdams.PLocalStableAdamsConjecture.CoherentEndBar
