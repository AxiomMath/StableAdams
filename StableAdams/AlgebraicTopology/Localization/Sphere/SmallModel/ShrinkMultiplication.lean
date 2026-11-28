module

public import StableAdams.AlgebraicTopology.Localization.Sphere.SmallModel.ShrinkSmashPower
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Opposite Simplicial StableAdams.SectionedFibrationClassification.SmashPow

noncomputable section

namespace StableAdams.EvenPicardSpectrum.MayRectification

universe u

theorem smallSlots_block {i j : ℕ} (x : FinU.{u} i ⊕ FinU.{u} j) :
    smallSlots (i + j) (blockEquiv.{u} i j x) =
      blockEquiv.{0} i j (Sum.map (smallSlots i) (smallSlots j) x) := by
  cases x <;> rfl

theorem smallSlots_block_inv {i j : ℕ} (x : FinU.{0} (i + j)) :
    (blockEquiv.{u} i j).symm ((smallSlots (i + j)).symm x) =
      Sum.map (smallSlots i).symm (smallSlots j).symm ((blockEquiv.{0} i j).symm x) := by
  apply (blockEquiv.{u} i j).injective
  apply (smallSlots (i + j)).injective
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, smallSlots_block]
  rw [show Sum.map (smallSlots i) (smallSlots j)
      (Sum.map (smallSlots i).symm (smallSlots j).symm ((blockEquiv.{0} i j).symm x)) =
      (blockEquiv.{0} i j).symm x from
        match (blockEquiv.{0} i j).symm x with
        | .inl a => congrArg Sum.inl (Equiv.apply_symm_apply _ a)
        | .inr a => congrArg Sum.inr (Equiv.apply_symm_apply _ a)]
  rw [Equiv.apply_symm_apply]

variable (X : StableAdams.SectionedFibrationClassification.SmashPow.PtSSet.{u})
  [∀ U : SimplexCategoryᵒᵖ, Small.{0} ((StableAdams.GammaSpaceHomotopyTheory.PtSSet.toSSet.obj X).obj U)]

theorem smallTuple_block {i j : ℕ} {U : SimplexCategoryᵒᵖ}
    (x : Tup X (FinU.{u} i) U) (y : Tup X (FinU.{u} j) U) :
    smallTuple X (i + j) U (reTup (blockEquiv.{u} i j) (sumTup x y)) =
      reTup (blockEquiv.{0} i j) (sumTup (smallTuple X i U x) (smallTuple X j U y)) := by
  apply Subtype.ext
  funext k
  change simplexShrink X U ((sumTup x y).val ((blockEquiv.{u} i j).symm ((smallSlots (i + j)).symm k))) =
    (sumTup (smallTuple X i U x) (smallTuple X j U y)).val ((blockEquiv.{0} i j).symm k)
  rw [smallSlots_block_inv]
  cases (blockEquiv.{0} i j).symm k <;> rfl

/-- The chart commutes with the existing positive multiplication before realization,
with the original order and the original two basepoint cases. -/
theorem smallTuple_multiplication {i j : ℕ} {U : SimplexCategoryᵒᵖ}
    (x : (FX X (i + 1)).obj U) (y : (FX X (j + 1)).obj U) :
    Equiv.optionCongr (smallTuple X (i + 1 + (j + 1)) U) (((mulPos X i j).app U).toFun (x, y)) =
      ((mulPos (smallPointed X) i j).app U).toFun
        (Equiv.optionCongr (smallTuple X (i + 1) U) x, Equiv.optionCongr (smallTuple X (j + 1) U) y) := by
  change _ = _
  cases x with
  | none =>
    rw [mulPos_pt_left]
    exact (mulPos_pt_left _).symm
  | some x =>
    cases y with
    | none =>
      exact (congrArg (Equiv.optionCongr (smallTuple X (i + 1 + (j + 1)) U))
        (mulPos_pt_right (X := X) (i := i) (j := j) (U := U) (some x))).trans
        (mulPos_pt_right (X := smallPointed X) (i := i) (j := j) (U := U) _).symm
    | some y =>
      rw [mulPos_some]
      change some (smallTuple X _ _ (reTup _ (sumTup x y))) =
        ((mulPos (smallPointed X) i j).app U).toFun
          (some (smallTuple X _ _ x), some (smallTuple X _ _ y))
      exact (congrArg some (smallTuple_block X x y)).trans
        (mulPos_some (smallTuple X _ _ x) (smallTuple X _ _ y)).symm

end StableAdams.EvenPicardSpectrum.MayRectification
