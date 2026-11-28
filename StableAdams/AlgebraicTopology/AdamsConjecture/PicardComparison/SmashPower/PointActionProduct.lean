module

public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.SmashPower.PointAction
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Simplicial
open StableAdams.GammaSpaceHomotopyTheory StableAdams.ConnectiveComplexKTheory.ContData

noncomputable section

namespace StableAdams.EvenPicardSpectrum.MayRectification

universe u

variable (X : PtSSet.{u}) [∀ U : SimplexCategoryᵒᵖ, Small.{0} ((PtSSet.toSSet.obj X).obj U)]

theorem nativeSmallLabelAct_cast {i j : ℕ} (e : i = j) (f : SM X i) (a : smallValue X i) :
    nativeSmallLabelAct X j (e ▸ f) (e ▸ a) =
      e ▸ nativeSmallLabelAct X i f a := by
  subst j
  rfl

theorem nativeSmallLabelAct_tensor (i j : ℕ) (f : SM X i) (g : SM X j)
    (a : smallValue X i) (b : smallValue X j) :
    nativeSmallLabelAct X (i + j) (tMs X i j f g) (nativePowerProduct (smallPointed X) a b) =
      nativePowerProduct (smallPointed X) (nativeSmallLabelAct X i f a) (nativeSmallLabelAct X j g b) := by
  let Y := smallPointed X
  cases i with
  | zero =>
    have hf : f = 1 := (subsingleton_SM_zero (X := X)).elim _ _
    let e := (Nat.zero_add j).symm
    have h : tMs X 0 j f g = e ▸ g := by
      rw [hf]
      exact (castN_of_sig (tMs_unit_left j g).symm e).symm
    cases (show Bool from a)
    · change nativeSmallLabelAct X (0 + j) (tMs X 0 j f g) (e ▸ nativePowerBase Y j) =
        e ▸ nativePowerBase Y j
      rw [h, nativeSmallLabelAct_cast, nativeSmallLabelAct_base]
    · change nativeSmallLabelAct X (0 + j) (tMs X 0 j f g) (e ▸ b) =
        e ▸ nativeSmallLabelAct X j g b
      rw [h, nativeSmallLabelAct_cast]
  | succ i =>
    cases j with
    | zero =>
      have hg : g = 1 := (subsingleton_SM_zero (X := X)).elim _ _
      have h : tMs X (i + 1) 0 f g = f := by
        rw [hg]
        exact (castN_of_sig (tMs_unit_right (i + 1) f).symm rfl).symm
      cases (show Bool from b)
      · change nativeSmallLabelAct X (i + 1) (tMs X (i + 1) 0 f g) (nativePowerBase Y (i + 1)) =
          nativePowerBase Y (i + 1)
        exact nativeSmallLabelAct_base X (i + 1) _
      · change nativeSmallLabelAct X (i + 1) (tMs X (i + 1) 0 f g) a = nativeSmallLabelAct X (i + 1) f a
        rw [h]
    | succ j => exact nativeSmallLabelAct_tensor_pos X i j f g a b

end StableAdams.EvenPicardSpectrum.MayRectification
