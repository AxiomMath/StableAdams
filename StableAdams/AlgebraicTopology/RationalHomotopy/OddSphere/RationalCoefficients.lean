module

public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import StableAdams.RingTheory.Localization.Int.PositiveSubmonoid
public import StableAdams.AlgebraicTopology.EilenbergMacLane.RationalHomology.Primitive
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRingsExact
import StableAdams.AlgebraicTopology.SingularHomology.Coefficients.IsoTransfer
import StableAdams.Tactic.Extensions

@[expose] public section

set_option autoImplicit false
open CategoryTheory Limits
open StableAdams.ArithmeticFractureSquare
noncomputable section

namespace StableAdams.OddSphereHomotopyType.Rational

def localizedRationalRingEquiv :
    ULift.{0} (LocalizationCalculus.R LocalizationCalculus.Spositive) ≃+* ℚ :=
  ULift.ringEquiv.trans LocalizationCalculus.equivRat.toRingEquiv

abbrev rationalRestriction :=
  ModuleCat.restrictScalars localizedRationalRingEquiv.toRingHom

def rationalRestrictionCoeffIso :
    rationalRestriction.obj (ModuleCat.of ℚ ℚ) ≅
      ModuleCat.of (ULift.{0} (LocalizationCalculus.R LocalizationCalculus.Spositive))
        (ULift.{0} (LocalizationCalculus.R LocalizationCalculus.Spositive)) :=
  LinearEquiv.toModuleIso
    ({ toFun := localizedRationalRingEquiv.symm
       invFun := localizedRationalRingEquiv
       left_inv := localizedRationalRingEquiv.apply_symm_apply
       right_inv := localizedRationalRingEquiv.symm_apply_apply
       map_add' := map_add localizedRationalRingEquiv.symm
       map_smul' := fun r (x : ℚ) => by
         change localizedRationalRingEquiv.symm (localizedRationalRingEquiv r * x) =
           r * localizedRationalRingEquiv.symm x
         rw [map_mul, RingEquiv.symm_apply_apply] } :
      rationalRestriction.obj (ModuleCat.of ℚ ℚ) ≃ₗ[_] _)

theorem isIso_localizedRational_of_rational {X Y : TopCat.{0}} (f : X ⟶ Y) (q : ℕ)
    (h : IsIso (Cohomology.push f q)) :
    IsIso (((AlgebraicTopology.singularHomologyFunctor
      (ModuleCat.{0} (ULift.{0} (LocalizationCalculus.R LocalizationCalculus.Spositive))) q).obj
      (ModuleCat.of (ULift.{0} (LocalizationCalculus.R LocalizationCalculus.Spositive))
        (ULift.{0} (LocalizationCalculus.R LocalizationCalculus.Spositive)))).map f) := by
  exact StrictLocalization.isIso_homologyMap_coeff rationalRestriction rationalRestrictionCoeffIso
    (TopCat.toSSet.map f) q h

end StableAdams.OddSphereHomotopyType.Rational
