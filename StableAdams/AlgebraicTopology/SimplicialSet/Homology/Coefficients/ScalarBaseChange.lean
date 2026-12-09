module

public import Mathlib.RingTheory.Flat.Basic
public import StableAdams.AlgebraicTopology.SingularHomology.Coefficients.IntegralComparison
public import Mathlib.CategoryTheory.EffectiveEpi.Comp
public import Mathlib.CategoryTheory.ExtremalEpi
public import StableAdams.AlgebraicTopology.KTheory.Connective.Localization.Homology.LevelOneUnitIntegral
public import StableAdams.AlgebraicTopology.KTheory.Connective.Localization.Homology.Unit
public import StableAdams.AlgebraicTopology.SingularHomology.Coefficients.Flat
public import Std.Internal.Order.Automation
public import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory AlgebraicTopology TauCeti
open StableAdams.ArithmeticFractureSquare StableAdams.ArithmeticFractureSquare.IntegralCoeff StableAdams.ArithmeticFractureSquare.FlatCoeff
open StableAdams.ArithmeticFractureSquare.PointNerve StableAdams.SimplicialSpaceRealization

noncomputable section

namespace StableAdams.SuspendedPowerMapDegree

private theorem hasCoproductsModZ :
    ∀ J : Type, Limits.HasColimitsOfShape (Discrete J) (ModuleCat.{0} ℤ) := fun _ => inferInstance

attribute [local instance] hasCoproductsModZ

theorem homology_ulift_int_scalar {X : SSet.{0}} (f : X ⟶ X) (n k : ℕ)
    (hf : SSet.homologyMap f (ModuleCat.of ℤ ℤ) n = k • 𝟙 _) :
    SSet.homologyMap f Zu n = k • 𝟙 _ := by
  let e := StableAdams.AlgebraicPermutativeCategories.RankLocal.cZ X n
  apply (cancel_mono e.hom).1
  calc
    SSet.homologyMap f Zu n ≫ e.hom =
        e.hom ≫ SSet.homologyMap f (ModuleCat.of ℤ ℤ) n :=
      StableAdams.AlgebraicPermutativeCategories.RankLocal.cZ_natural f n
    _ = (k • 𝟙 _) ≫ e.hom := by rw [hf]; simp

theorem homology_flat_scalar (R : Type) [CommRing R] [Module.Flat ℤ R]
    {X : SSet.{0}} (f : X ⟶ X) (n k : ℕ)
    (hf : SSet.homologyMap f (ModuleCat.of ℤ ℤ) n = k • 𝟙 _) :
    SSet.homologyMap f (ModuleCat.of R R) n = k • 𝟙 _ := by
  let := isIso_bAbs R X n
  apply (cancel_epi (bAbs R X n)).1
  calc
    bAbs R X n ≫ SSet.homologyMap f (ModuleCat.of R R) n =
        (tensR R).map (SSet.homologyMap f Zu n) ≫ bAbs R X n :=
      (StableAdams.AlgebraicPermutativeCategories.RankLocal.bAbs_naturality R f n).symm
    _ = bAbs R X n ≫ (k • 𝟙 _) := by
      rw [homology_ulift_int_scalar f n k hf]
      simp

end StableAdams.SuspendedPowerMapDegree
