module

public import StableAdams.AlgebraicTopology.Localization.Sphere.SmashPower.HomotopyGroup
public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.PicardMap.LocalSphereInvertible
import StableAdams.AlgebraicTopology.Localization.Sphere.SmallModel.RealizedMultiplication
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory StableAdams.ArithmeticFractureSquare StableAdams.ArithmeticFractureSquare.LocalizedSphereDegree
open StableAdams.ArithmeticFractureSquare.StrictLocalizationHomotopy StableAdams.ArithmeticFractureSquare.SphereDegree
open StableAdams.ConnectiveComplexKTheory.ContData StableAdams.SectionedFibrationClassification.CBar StableAdams.GammaSpaceHomotopyTheory Topology
open scoped TensorProduct
noncomputable section
namespace StableAdams.EvenPicardSpectrum.MayRectification
variable (p : ℕ) [Fact p.Prime] (m : ℕ)
local notation "X" => singularLocalTwoSphere p
local notation "T" => commonRealPointed X m
local notation "S" => LocalizationCalculus.Spos p
private abbrev integralSphere (m : ℕ) := spherePt.{1} (2*m+2)
local notation "D" => integralSphere m

def originalPositiveIntegralToSmallSphere : C((D).carrier,(T).X) :=
  (show C(RV X (m+1),(T).X) from ⟨_,(smallPowerTensorHomeo X m).continuous⟩).comp
    ((originalMayPositiveDegreeSphereEquiv p m).toFun.comp (eta S D))

theorem originalPositiveIntegralToSmallSphere_point :
    originalPositiveIntegralToSmallSphere p m (D).base = (T).pt := by
  change smallPowerTensorHomeo X m ((originalMayPositiveDegreeSphereEquiv p m).toFun (eta S D (D).base)) = _
  rw [eta_base, (originalMayPositiveDegreeSphereEquiv p m).map_base]
  exact smallPowerTensorHomeo_point X m

private def shrinkPi (n : ℕ) :=
  HomotopyGroup.homeomorphMulEquivOfEq (N := Fin (n+2))
    (smallPowerTensorHomeo X m) (smallPowerTensorHomeo_point X m)

def originalPositiveSmallLocalizedPiEquiv (n : ℕ) :
    Additive (HomotopyGroup (Fin (n+2)) (T).X (T).pt) ≃+
      LocalizationCalculus.R S ⊗[ℤ] Additive (HomotopyGroup (Fin (n+2)) (D).carrier (D).base) :=
  (shrinkPi p m n).symm.toAdditive.trans (originalMayPositiveLocalizedPiEquiv p m n)

theorem originalPositiveIntegralToSmallSphere_one_tmul (n : ℕ)
    (a : Additive (HomotopyGroup (Fin (n+2)) (D).carrier (D).base)) :
    originalPositiveSmallLocalizedPiEquiv p m n
      ((HomotopyGroup.mapHom (N := Fin (n+2)) (originalPositiveIntegralToSmallSphere p m)
        (originalPositiveIntegralToSmallSphere_point p m)).toAdditive a) = 1 ⊗ₜ[ℤ] a := by
  let z := (HomotopyGroup.mapHom (N := Fin (n+2)) (originalMayPositiveDegreeSphereEquiv p m).toFun
    (originalMayPositiveDegreeSphereEquiv p m).map_base).toAdditive (etaPi S D n a)
  have e : (HomotopyGroup.mapHom (N := Fin (n+2)) (originalPositiveIntegralToSmallSphere p m)
      (originalPositiveIntegralToSmallSphere_point p m)).toAdditive a = (shrinkPi p m n).toAdditive z := by
    change HomotopyGroup.map _ _ _ = HomotopyGroup.map _ _ (HomotopyGroup.map _ _ (HomotopyGroup.map _ _ _))
    rw [HomotopyGroup.map_comp_apply]
    exact (HomotopyGroup.map_comp_apply _ (smallPowerTensorHomeo_point X m) _
      (by change (originalMayPositiveDegreeSphereEquiv p m).toFun (eta S D (D).base) = _
          rw [eta_base, (originalMayPositiveDegreeSphereEquiv p m).map_base]) (Additive.toMul a)).symm
  rw [e]
  change originalMayPositiveLocalizedPiEquiv p m n ((shrinkPi p m n).toAdditive.symm
    ((shrinkPi p m n).toAdditive z)) = _
  rw [AddEquiv.symm_apply_apply]
  exact originalMayPositiveLocalizedPiEquiv_unit p m n a

end StableAdams.EvenPicardSpectrum.MayRectification
