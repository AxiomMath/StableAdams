module

public import StableAdams.AlgebraicGeometry.Analytification.SimplicialScheme.SingularBisimplicialSet
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.AlgebraicTopology.SimplicialSet.Homology.Basic
public import Mathlib.GroupTheory.Nilpotent
public import StableAdams.AlgebraicGeometry.EtaleHomotopy.AnalyticComparison.SingularHypercover.TripleDiagonal
public import StableAdams.Algebra.Homology.ModuleCat.FieldDuality
import StableAdams.AlgebraicGeometry.Analytification.FiniteHomology.BisimplicialDiagonal
import StableAdams.Tactic.Extensions

@[expose] public section

noncomputable section
open CategoryTheory AlgebraicGeometry Opposite
open scoped Simplicial
namespace StableAdams.AnalyticFiniteHomology
open StableAdams.AlgebraicPermutativeCategories StableAdams.EtaleHomotopyType.AnalyticMiddle

def FiniteTypePointHomology (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (Z : Over SpecC) (_ : LocallyOfFiniteType Z.hom) (_ : CompactSpace Z.left) (n : ℕ),
    FiniteDimensional (ZMod p) (SSet.homology (C := ModuleCat.{0} (ZMod p))
      (TopCat.toSSet.obj (ptFunctor.obj Z)) (ModuleCat.of (ZMod p) (ZMod p)) n)

def AffinePointHomology (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (Z : Over SpecC) (_ : IsAffine Z.left) (_ : LocallyOfFiniteType Z.hom) (n : ℕ),
    FiniteDimensional (ZMod p) (SSet.homology (C := ModuleCat.{0} (ZMod p))
      (TopCat.toSSet.obj (ptFunctor.obj Z)) (ModuleCat.of (ZMod p) (ZMod p)) n)

theorem finite_singX_of_finite_type_point_homology
    (p : ℕ) [Fact p.Prime] (hfinite : FiniteTypePointHomology p)
    (X : SimplicialObject (Over SpecC))
    (hL : ∀ m : ℕ, LocallyOfFiniteType (X.obj (op ⦋m⦌)).hom)
    (hC : ∀ m : ℕ, CompactSpace (X.obj (op ⦋m⦌)).left) (n : ℕ) :
    FiniteDimensional (ZMod p) (StableAdams.ArithmeticFractureSquare.FieldDuality.H
      ((singX ptFunctor (X := X)).chainComplex (ModuleCat.of (ZMod p) (ZMod p))) n) :=
  finite_singX_of_level_homology (ZMod p) ptFunctor X
    (fun m q => hfinite (X.obj (op ⦋m⦌)) (hL m) (hC m) q) n

end StableAdams.AnalyticFiniteHomology
