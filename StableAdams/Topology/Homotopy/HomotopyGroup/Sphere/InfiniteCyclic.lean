module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.Homotopy.HomotopyGroup
import StableAdams.Topology.Homotopy.HomotopyGroup.Sphere.Circle
import StableAdams.Topology.Homotopy.HomotopyGroup.Sphere.InfiniteCyclicOfInjective
import StableAdams.Geometry.Manifold.Degree.GeneratorInfiniteOrder
import StableAdams.Tactic.Extensions

@[expose] public section



namespace StableAdams.ArithmeticFractureSquare.PontryaginThomDegree.SpherePi

theorem pin_sphere_n_mulEquiv_int (n : ℕ)
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1) :
    Nonempty
      (HomotopyGroup.Pi (n + 1) (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1) x ≃*
        Multiplicative ℤ) := by
  cases n with
  | zero =>
      exact pin_sphere_zero_mulEquiv_int x
  | succ n =>
      exact nonempty_target_mulEquiv_int_of_zpow_injective x
        (diagonalGenerator_zpow_injective (d := n + 2) (by omega))

end StableAdams.ArithmeticFractureSquare.PontryaginThomDegree.SpherePi
