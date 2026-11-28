module

public import StableAdams.AlgebraicTopology.AdamsConjecture.TeichmullerCharacter.RadialComparison
public import Mathlib.Topology.Homotopy.Equiv
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory

noncomputable section

namespace StableAdams.SuspendedPowerMapDegree

def circleUnitsHomotopyEquiv : ContinuousMap.HomotopyEquiv Circle ℂˣ where
  toFun := ⟨StableAdams.ArithmeticFractureSquare.Radial.incl, StableAdams.ArithmeticFractureSquare.Radial.continuous_incl⟩
  invFun := ⟨StableAdams.ArithmeticFractureSquare.Radial.retr, StableAdams.ArithmeticFractureSquare.Radial.continuous_retr⟩
  left_inv := by
    have h : (⟨StableAdams.ArithmeticFractureSquare.Radial.retr, StableAdams.ArithmeticFractureSquare.Radial.continuous_retr⟩ :
        C(ℂˣ, Circle)).comp
        ⟨StableAdams.ArithmeticFractureSquare.Radial.incl, StableAdams.ArithmeticFractureSquare.Radial.continuous_incl⟩ =
        ContinuousMap.id Circle := ContinuousMap.ext StableAdams.ArithmeticFractureSquare.Radial.retr_incl
    rw [h]
  right_inv := ⟨StableAdams.ArithmeticFractureSquare.Radial.deformation.toHomotopy.symm⟩

end StableAdams.SuspendedPowerMapDegree
