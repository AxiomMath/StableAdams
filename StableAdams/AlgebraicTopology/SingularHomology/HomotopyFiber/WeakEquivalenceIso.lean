module

public import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.RationalFiber.StraighteningSectionHomology
public import StableAdams.Topology.Homotopy.SerreFibration.TrivialFibration
public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.HomotopyGroup.SingularWeakEquivalence
public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.SingularCounit.CWTriad
public import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Simplicial StableAdams.GammaSpaceHomotopyTheory StableAdams.ArithmeticFractureSquare StableAdams.ConnectiveComplexKTheory
open StableAdams.ArithmeticFractureSquare.SimplicialModel StableAdams.ArithmeticFractureSquare.Serre
open StableAdams.ArithmeticFractureSquare.PathModels

noncomputable section
universe u

namespace StableAdams.RankOneFiberDegree

def weakSingularHomologyIso (R : Type u) [CommRing R] (k : ℕ)
    {X Y : TopCat.{u}} (f : X ⟶ Y) (hf : IsCubicalWeakEquivalence f.hom) :
    NH R k (TopCat.toSSet.obj X) ≅ NH R k (TopCat.toSSet.obj Y) :=
  weakNormalizedHomologyIso R k (TopCat.toSSet.map f)
    (BKCompleteness.isWeakEquivalence_toSSet_map f
      (SingularCounitTriad.isWeakHomotopyEquivalence_of_isCubicalWeakEquivalence hf))

@[simp] theorem weakSingularHomologyIso_hom (R : Type u) [CommRing R] (k : ℕ)
    {X Y : TopCat.{u}} (f : X ⟶ Y) (hf : IsCubicalWeakEquivalence f.hom) :
    (weakSingularHomologyIso R k f hf).hom = nH R k (TopCat.toSSet.map f) := rfl

variable (n : ℕ) (I : Fin n → ℕ) (S : Finset (Fin n))

variable (R : Type 1) [CommRing R] (k : ℕ)

end StableAdams.RankOneFiberDegree
