module

public import StableAdams.AlgebraicGeometry.EtaleHomotopy.AnalyticComparison.SingularHypercover.TripleDiagonal
public import StableAdams.AlgebraicTopology.Completion.ModPHomologyEquivalence
public import StableAdams.Algebra.Homology.EilenbergZilber.AlexanderWhitneyShuffle
import StableAdams.Algebra.Homology.TotalComplex.FiniteHomologyOfRows
import StableAdams.Algebra.Homology.EilenbergZilber.Normalized
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

noncomputable section
open CategoryTheory Limits Opposite AlgebraicTopology
open scoped Simplicial
universe u
namespace StableAdams.AnalyticFiniteHomology
open StableAdams.ConnectiveComplexKTheory.SimplicialSerreSpectralSequence.EilenbergZilber

abbrev linearBis (k : Type u) [Field k] (B : SimplicialObject SSet.{u}) :
    BisimplicialObject (ModuleCat.{u} k) :=
  B ⋙ (SimplicialObject.whiskering _ _).obj (sigmaConst.obj (ModuleCat.of k k))

def diagonalLinearIso (k : Type u) [Field k] (B : SimplicialObject SSet.{u}) :
    BisimplicialObject.diag.obj (linearBis k B) ≅
      (SimplicialObject.whiskering _ _).obj (sigmaConst.obj (ModuleCat.of k k)) |>.obj
        (StableAdams.AlgebraicPermutativeCategories.bisimplicialDiag.obj B) :=
  NatIso.ofComponents (fun _ => Iso.refl _) (by
    intro a b f
    change (sigmaConst.obj (ModuleCat.of k k)).map ((B.map f).app a) ≫
      (sigmaConst.obj (ModuleCat.of k k)).map ((B.obj b).map f) =
      (sigmaConst.obj (ModuleCat.of k k)).map ((B.map f).app a ≫ (B.obj b).map f)
    exact ((sigmaConst.obj (ModuleCat.of k k)).map_comp _ _).symm)

theorem finite_diagonal_homology (k : Type u) [Field k] [Finite k]
    (B : SimplicialObject SSet.{u})
    (h : ∀ p q, FiniteDimensional k (SSet.homology (C := ModuleCat.{u} k) (B.obj (op ⦋p⦌)) (ModuleCat.of k k) q))
    (n : ℕ) : FiniteDimensional k
      (SSet.homology (C := ModuleCat.{u} k) (StableAdams.AlgebraicPermutativeCategories.bisimplicialDiag.obj B) (ModuleCat.of k k) n) := by
  have ht : FiniteDimensional k ((BisimplicialObject.F₁.obj (linearBis k B)).homology n) :=
    finite_total_of_columns n (BisimplicialObject.doubleComplex (linearBis k B))
      (fun p q => h p q)
  have hd : FiniteDimensional k ((BisimplicialObject.F₂.obj (linearBis k B)).homology n) :=
    Module.Finite.equiv
      ((BisimplicialObject.eilenbergZilber (linearBis k B)).toHomologyIso n).toLinearEquiv
  change FiniteDimensional k (((alternatingFaceMapComplex (ModuleCat.{u} k)).obj
    (BisimplicialObject.diag.obj (linearBis k B))).homology n) at hd
  exact Module.Finite.equiv (HomologicalComplex.homologyMapIso
    ((alternatingFaceMapComplex (ModuleCat.{u} k)).mapIso (diagonalLinearIso k B)) n).toLinearEquiv

def concreteHomologyEquiv {k : Type u} [Field k]
    (C : ChainComplex (ModuleCat.{u} k) ℕ) (n : ℕ) :
    C.homology n ≃ₗ[k] StableAdams.ArithmeticFractureSquare.FieldDuality.H C n :=
  ((C.homologyIsoSc' (n+1) n (n-1) (by simp)
    (StableAdams.ArithmeticFractureSquare.BKModP.down_next n)).toLinearEquiv.trans
    (C.sc' (n+1) n (n-1)).moduleCatHomologyIso.toLinearEquiv).trans
    (Submodule.quotEquivOfEq _ _ (StableAdams.ArithmeticFractureSquare.BKModP.comap_range_eq
      (C.sc' (n+1) n (n-1)))).symm

theorem finite_concrete_homology_iff {k : Type u} [Field k]
    (C : ChainComplex (ModuleCat.{u} k) ℕ) (n : ℕ) :
    FiniteDimensional k (StableAdams.ArithmeticFractureSquare.FieldDuality.H C n) ↔
      FiniteDimensional k (C.homology n) := by
  constructor
  · intro h
    exact Module.Finite.equiv (concreteHomologyEquiv C n).symm
  · intro h
    exact Module.Finite.equiv (concreteHomologyEquiv C n)

theorem finite_singX_of_level_homology (k : Type u) [Field k] [Finite k]
    {S : AlgebraicGeometry.Scheme.{u}} (An : Over S ⥤ TopCat.{u})
    (X : SimplicialObject (Over S))
    (h : ∀ p q, FiniteDimensional k
      (SSet.homology (C := ModuleCat.{u} k)
        (TopCat.toSSet.obj (An.obj (X.obj (op ⦋p⦌)))) (ModuleCat.of k k) q)) (n : ℕ) :
    FiniteDimensional k (StableAdams.ArithmeticFractureSquare.FieldDuality.H
      ((StableAdams.EtaleHomotopyType.AnalyticMiddle.singX An (X := X)).chainComplex (ModuleCat.of k k)) n) := by
  apply (finite_concrete_homology_iff _ n).mpr
  exact finite_diagonal_homology k (X ⋙ An ⋙ TopCat.toSSet) h n

end StableAdams.AnalyticFiniteHomology
