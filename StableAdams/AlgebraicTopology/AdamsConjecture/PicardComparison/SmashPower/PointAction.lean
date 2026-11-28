module

public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.SmashPower.Point
public import StableAdams.AlgebraicTopology.SphericalFibration.SelfEquivalence.GradedPermutativeCategory
public import StableAdams.AlgebraicTopology.Localization.Sphere.SmallModel.ShrinkSmashPower
import StableAdams.AlgebraicTopology.Localization.Sphere.SmallModel.RealizedMultiplication
import StableAdams.Tactic.Extensions

@[expose] public section

open StableAdams.GammaSpaceHomotopyTheory StableAdams.ConnectiveComplexKTheory.ContData
open CategoryTheory Simplicial

noncomputable section

namespace StableAdams.EvenPicardSpectrum.MayRectification

universe u

variable (X : PtSSet.{u})
  [∀ U : SimplexCategoryᵒᵖ, Small.{0} ((PtSSet.toSSet.obj X).obj U)]

abbrev smallValue := nativePowerValue (smallPointed X)

def nativeSmallLabelAct (n : ℕ) (f : SM X n) (a : smallValue X n) : smallValue X n := by
  cases n with
  | zero => exact a
  | succ n => exact (smallPowerTensorHomeo X n) (sv f ((smallPowerTensorHomeo X n).symm a))

theorem nativeSmallLabelAct_pos (n : ℕ) (f : SM X (n + 1))
    (a : RV (smallPointed X) (n + 1)) :
    nativeSmallLabelAct X (n + 1) f a =
      (smallPowerTensorHomeo X n) (sv f ((smallPowerTensorHomeo X n).symm a)) := rfl

theorem nativeSmallLabelAct_mul (n : ℕ) (f g : SM X n) (a : smallValue X n) :
    nativeSmallLabelAct X n (f * g) a =
      nativeSmallLabelAct X n g (nativeSmallLabelAct X n f a) := by
  cases n with
  | zero => rfl
  | succ n =>
    let e := smallPowerTensorHomeo X n
    change e (sv (f * g) (e.symm a)) = e (sv g (e.symm (e (sv f (e.symm a)))))
    rw [sv_mul, Homeomorph.symm_apply_apply]

theorem nativeSmallLabelAct_base (n : ℕ) :
    ∀ f : SM X n, nativeSmallLabelAct X n f (nativePowerBase (smallPointed X) n) =
      nativePowerBase (smallPointed X) n := by
  cases n with
  | zero => intro f; rfl
  | succ n =>
    intro f
    let e := smallPowerTensorHomeo X n
    change e (sv f (e.symm (rpt (smallPointed X) (n + 1)))) = rpt (smallPointed X) (n + 1)
    rw [← smallPowerTensorHomeo_point X n, Homeomorph.symm_apply_apply, sv_base]

theorem nativeSmallLabelAct_tensor_pos (i j : ℕ) (f : SM X (i + 1)) (g : SM X (j + 1))
    (a : RV (smallPointed X) (i + 1)) (b : RV (smallPointed X) (j + 1)) :
    nativeSmallLabelAct X (i + 1 + (j + 1)) (tMs X _ _ f g)
      (nativePowerProduct (smallPointed X) a b) =
    nativePowerProduct (smallPointed X) (nativeSmallLabelAct X _ f a) (nativeSmallLabelAct X _ g b) := by
  let e := smallPowerTensorHomeo X i
  let e' := smallPowerTensorHomeo X j
  have ha : a = e (e.symm a) := (e.apply_symm_apply _).symm
  have hb : b = e' (e'.symm b) := (e'.apply_symm_apply _).symm
  rw [ha, hb]
  change smallPowerTensorHomeo X (i + 1 + j) (sv (tMs X (i + 1) (j + 1) f g)
      ((smallPowerTensorHomeo X (i + 1 + j)).symm
        (tV (smallPointed X) (i := i + 1) (j := j + 1) (e (e.symm a)) (e' (e'.symm b))))) =
    tV (smallPointed X) (i := i + 1) (j := j + 1)
      (e (sv f (e.symm (e (e.symm a))))) (e' (sv g (e'.symm (e' (e'.symm b)))))
  rw [← smallPowerTensorHomeo_mul X i j, Homeomorph.symm_apply_apply,
    Homeomorph.symm_apply_apply, Homeomorph.symm_apply_apply, tMs_tV,
    smallPowerTensorHomeo_mul]

end StableAdams.EvenPicardSpectrum.MayRectification
