module

public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import StableAdams.AlgebraicTopology.EilenbergMacLane.RationalHomology.Defs
public import TauCeti.Topology.Homotopy.HomotopyGroup.WeakHomotopyEquivalence
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.HomotopyGroup.SingularWeakEquivalence
import StableAdams.AlgebraicTopology.SimplicialSet.Homology.QuasiIso.WeakEquivalence
import StableAdams.AlgebraicTopology.EilenbergMacLane.RationalHomology.CircleWeakEquivalence
import StableAdams.AlgebraicTopology.EilenbergMacLane.RationalHomology.SphereHomology
import StableAdams.Tactic.Extensions

@[expose] public section

set_option autoImplicit false
open CategoryTheory HomologicalComplex
noncomputable section

namespace StableAdams.OddSphereHomotopyType.Rational.EM

theorem isIso_homologyMap_of_weakEquivalence {X Y : Type}
    [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y))
    (hf : f.IsWeakHomotopyEquivalence) (q : ℕ) :
    IsIso (SSet.homologyMap (TopCat.toSSet.map (TopCat.ofHom f))
      (ModuleCat.of ℚ ℚ) q) := by
  have hw := StableAdams.ArithmeticFractureSquare.BKCompleteness.isWeakEquivalence_toSSet_map' f hf
  exact (quasiIsoAt_iff_isIso_homologyMap _ q).mp
    ((StableAdams.ArithmeticFractureSquare.SimplicialModel.quasiIso_chainComplexMap_of_weakEquivalence
      (TopCat.toSSet.map (TopCat.ofHom f)) hw ℚ).quasiIsoAt q)

end EM

open EM

theorem oddEM_one : OddEM 1 := by
  intro Z _ h q
  obtain ⟨f, hf⟩ := exists_weakEquivalence_circle h
  have hi := isIso_homologyMap_of_weakEquivalence f hf q
  let e := (asIso (SSet.homologyMap (TopCat.toSSet.map (TopCat.ofHom f))
    (ModuleCat.of ℚ ℚ) q)).toLinearEquiv
  obtain ⟨hfin, hrank⟩ := circle_homology_finite_finrank q
  exact ⟨Module.Finite.equiv e, by rw [← e.finrank_eq, hrank]⟩

end StableAdams.OddSphereHomotopyType.Rational
