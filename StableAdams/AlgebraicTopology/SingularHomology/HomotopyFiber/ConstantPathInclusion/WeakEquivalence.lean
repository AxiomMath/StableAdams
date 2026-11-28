module

public import StableAdams.AlgebraicTopology.FractureSquare.FracturePullback.Exactness.LocalizationFiber
import StableAdams.Topology.Homotopy.SerreFibration.PathInvariance
import StableAdams.AlgebraicTopology.SingularHomology.HomotopyFiber.Basic
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Simplicial StableAdams.ArithmeticFractureSquare StableAdams.ArithmeticFractureSquare.Serre StableAdams.ArithmeticFractureSquare.PathModels
open StableAdams.ArithmeticFractureSquare.RigidReedyU.AbsFib StableAdams.ArithmeticFractureSquare.RigidReedyU.FibTr
open StableAdams.GammaSpaceHomotopyTheory.RealizationPiZero StableAdams.ConnectiveComplexKTheory.Principalization

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
universe u

namespace StableAdams.RankOneFiberDegree

theorem constantFibreInclusion_weak_iff
    {F E B F' E' B' : Type u}
    [TopologicalSpace F] [TopologicalSpace E] [TopologicalSpace B]
    [TopologicalSpace F'] [TopologicalSpace E'] [TopologicalSpace B']
    (j : C(F, E)) (p : C(E, B)) (j' : C(F', E')) (p' : C(E', B'))
    (aF : C(F, F')) (aE : C(E, E')) (aB : C(B, B'))
    (b : B) (b' : B') (hz : ∀ x, p (j x) = b) (hz' : ∀ x, p' (j' x) = b')
    (hj : aE.comp j = j'.comp aF) (hp : p'.comp aE = aB.comp p)
    (hb : aB b = b')
    (hF : IsCubicalWeakEquivalence aF) (hE : IsCubicalWeakEquivalence aE)
    (hB : IsCubicalWeakEquivalence aB) :
    IsCubicalWeakEquivalence (cmp₀ j p b hz) ↔
      IsCubicalWeakEquivalence (cmp₀ j' p' b' hz') := by
  subst b'
  have hs := cmp_square j p j' p' aF aE aB b hz hz' hj hp
  change (cmp₀ j' p' (aB b) hz').comp aF =
    (homotopyFibreSquareMap aE aB hp b).comp (cmp₀ j p b hz) at hs
  have hw := homotopyFibreSquareMap_weak aE aB hp hE hB b
  constructor
  · intro h
    apply cweak_of_comp_right hF
    rw [hs]
    exact hw.comp h
  · intro h
    apply cweak_of_comp_left hw
    rw [← hs]
    exact h.comp hF

end StableAdams.RankOneFiberDegree
