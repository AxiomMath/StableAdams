module

public import StableAdams.RingTheory.Localization.Int.PositiveSubmonoid
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.AlgebraicTopology.SingularHomology.Basic
public import Mathlib.CategoryTheory.Limits.Lattice
public import Mathlib.CategoryTheory.Limits.Shapes.Countable
public import Mathlib.CategoryTheory.Limits.Sifted
public import Mathlib.GroupTheory.Torsion
public import Mathlib.Order.CompletePartialOrder
public import StableAdams.Topology.Homotopy.Telescope.Basic
public import TauCeti.Topology.Homotopy.HomotopyGroup.Map
import StableAdams.AlgebraicTopology.Localization.Acyclicity.HomologyEquivalenceTensor
import StableAdams.Tactic.Extensions

@[expose] public section

set_option autoImplicit false

open CategoryTheory AlgebraicTopology
open StableAdams.ArithmeticFractureSquare StableAdams.ArithmeticFractureSquare.Telescope
open scoped Topology Topology.Homotopy

universe u

namespace StableAdams.OddSphereHomotopyType.Rational

theorem isOfFinOrder_of_homologyIso
    {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    [SimplyConnectedSpace X] [SimplyConnectedSpace Y]
    (f : C(X, Y)) (x : X)
    (hX : HasPointedCWType X x) (hY : HasPointedCWType Y (f x))
    (hH : ∀ n : ℕ, IsIso (((singularHomologyFunctor
      (ModuleCat.{u} (ULift.{u} (LocalizationCalculus.R LocalizationCalculus.Spositive))) n).obj
        (ModuleCat.of (ULift.{u} (LocalizationCalculus.R LocalizationCalculus.Spositive))
          (ULift.{u} (LocalizationCalculus.R LocalizationCalculus.Spositive)))).map (TopCat.ofHom f)))
    (k : ℕ) (a : HomotopyGroup.Pi (k + 2) X x)
    (ha : HomotopyGroup.map f (rfl : f x = f x) a = 1) : IsOfFinOrder a := by
  obtain ⟨s, hs, hsa⟩ := SimplyConnectedRComparison.sTorsion_ker
    LocalizationCalculus.Spositive f x k
    (SimplyConnectedRComparison.fiber_sTorsion LocalizationCalculus.Spositive
      (rfl : f x = f x) hX hY hH k)
    (Additive.ofMul a) (congrArg Additive.ofMul ha)
  exact isOfFinOrder_iff_zpow_eq_one.2
    ⟨s, ne_of_gt (show (0 : ℤ) < s from hs), congrArg Additive.toMul hsa⟩

theorem isMulTorsion_of_homologyIso
    {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    [SimplyConnectedSpace X] [SimplyConnectedSpace Y]
    (f : C(X, Y)) (x : X)
    (hX : HasPointedCWType X x) (hY : HasPointedCWType Y (f x))
    (hH : ∀ n : ℕ, IsIso (((singularHomologyFunctor
      (ModuleCat.{u} (ULift.{u} (LocalizationCalculus.R LocalizationCalculus.Spositive))) n).obj
        (ModuleCat.of (ULift.{u} (LocalizationCalculus.R LocalizationCalculus.Spositive))
          (ULift.{u} (LocalizationCalculus.R LocalizationCalculus.Spositive)))).map (TopCat.ofHom f)))
    (k : ℕ) [Subsingleton (HomotopyGroup.Pi (k + 2) Y (f x))] :
    IsMulTorsion (HomotopyGroup.Pi (k + 2) X x) :=
  fun a => isOfFinOrder_of_homologyIso f x hX hY hH k a (Subsingleton.elim _ _)

end StableAdams.OddSphereHomotopyType.Rational
