module

public import StableAdams.AlgebraicTopology.GammaSpace.GroupCompletion.Recognition
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar
import StableAdams.Tactic.Extensions

@[expose] public section

open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.SpectrificationSegalCondition StableAdams.GammaSpaceHomotopyTheory.SegalSpectrification StableAdams.GammaSpaceHomotopyTheory.SegalSpectrification.CoherentGamma
open StableAdams.ConnectiveComplexKTheory.KGeom.Virtual.SInv.Pi1Gen

namespace StableAdams.McDuffSegalGroupCompletion

private def integerRankInclusion : Multiplicative ℕ →* Multiplicative ℤ where
  toFun rank := Multiplicative.ofAdd (Int.ofNat (Multiplicative.toAdd rank))
  map_one' := rfl
  map_mul' _ _ := congrArg Multiplicative.ofAdd (Int.natCast_add _ _)

/-- The specified nonnegative and integral rank coordinates give the component group
completion, provided the actual Γ-map induces the natural-number inclusion in those
coordinates. -/
theorem pi0GroupCompletion_of_rank {A B : GammaSpace.{1}} (hA : A.IsSpecial)
    (hB : B.IsSpecial) (φ : A ⟶ B)
    (sourceRank : (lev (srcSp A hA) 1).π₀ ≃* Multiplicative ℕ)
    (targetRank : (lev (srcSp B hB) 1).π₀ ≃* Multiplicative ℤ)
    (rankMap : ∀ a, Multiplicative.toAdd (targetRank (pi0Can hA hB φ a)) =
      Int.ofNat (Multiplicative.toAdd (sourceRank a))) :
    Pi0GroupCompletion hA hB φ := by
  intro G _ f
  let generator := Multiplicative.ofAdd (1 : ℕ)
  let value := f (sourceRank.symm generator)
  let extension : Multiplicative ℤ →* G := zpowersHom G value
  let g := extension.comp targetRank.toMonoidHom
  refine ⟨g, DFunLike.ext _ _ fun a => ?_, fun candidate agrees => ?_⟩
  · have sourcePow : sourceRank a = generator ^ Multiplicative.toAdd (sourceRank a) := by
      rw [← ofAdd_nsmul, smul_eq_mul]
      simp
    have repr : a = sourceRank.symm generator ^ Multiplicative.toAdd (sourceRank a) := by
      apply sourceRank.injective
      rw [_root_.map_pow, MulEquiv.apply_symm_apply]
      exact sourcePow
    change value ^ Multiplicative.toAdd (targetRank (pi0Can hA hB φ a)) = f a
    rw [rankMap, show Int.ofNat (Multiplicative.toAdd (sourceRank a)) =
      ((Multiplicative.toAdd (sourceRank a) : ℕ) : ℤ) from rfl, zpow_natCast]
    exact ((congrArg f repr).trans (_root_.map_pow f _ _)).symm
  · have coord : ∀ a, targetRank (pi0Can hA hB φ a) = integerRankInclusion (sourceRank a) :=
      fun a => Multiplicative.toAdd.injective (rankMap a)
    have atGenerator : targetRank.symm (Multiplicative.ofAdd 1) =
        pi0Can hA hB φ (sourceRank.symm generator) := by
      apply targetRank.injective
      rw [MulEquiv.apply_symm_apply, coord, MulEquiv.apply_symm_apply]
      rfl
    have same : candidate.comp targetRank.symm.toMonoidHom = extension := by
      apply MonoidHom.ext_mint
      rw [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, atGenerator]
      change (candidate.comp (pi0Can hA hB φ)) (sourceRank.symm generator) = value ^ (1 : ℤ)
      rw [agrees, zpow_one]
    exact DFunLike.ext _ _ fun b => by
      simpa [g] using DFunLike.congr_fun same (targetRank b)

end StableAdams.McDuffSegalGroupCompletion
