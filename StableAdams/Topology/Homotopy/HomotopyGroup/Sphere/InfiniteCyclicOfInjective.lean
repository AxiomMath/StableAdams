module

public import StableAdams.Geometry.Manifold.PontryaginThom.Generator
import Mathlib.Tactic.Linter.HaveILetI
import StableAdams.Topology.Homotopy.HomotopyGroup.Sphere.BasepointReflection
import StableAdams.Topology.Homotopy.HomotopyGroup.Sphere.Cyclicity
import StableAdams.Topology.Homotopy.HomotopyGroup.Sphere.InfiniteCyclicGroup
import StableAdams.Geometry.Manifold.PontryaginThom.SingletonLocalNormalForm
import StableAdams.Tactic.Extensions

@[expose] public section



noncomputable section

open scoped Topology unitInterval RealInnerProductSpace

namespace StableAdams.ArithmeticFractureSquare.PontryaginThomDegree.SpherePi

/-- Surjectivity from the signed local normal form and injectivity from any
independent detector together identify the canonical diagonal homotopy group
with the integers. -/
theorem nonempty_diagonalSpherePi_mulEquiv_int_of_zpow_injective
    {d : ℕ} (hd : 0 < d) :
    letI : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
    ∀ (hinj : Function.Injective
        (fun z : ℤ => (diagonalGeneratorClass d) ^ z)),
      Nonempty (DiagonalSpherePi d ≃* Multiplicative ℤ) := by
  letI : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  intro hinj
  apply nonempty_mulEquiv_multiplicative_int_of_zpow_bijective
    (diagonalGeneratorClass d)
  exact ⟨hinj,
    diagonalGenerator_zpow_surjective_of_principle hd
      (SmoothRegularLoop.singletonLocalNormalFormPrinciple d)⟩

/-- Transport the canonical-basepoint classification to an arbitrary point of
the same unit sphere. -/
theorem nonempty_spherePi_mulEquiv_int_of_zpow_injective
    {d : ℕ} (hd : 0 < d) :
    letI : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
    ∀ (hinj : Function.Injective
        (fun z : ℤ => (diagonalGeneratorClass d) ^ z))
      (x : UnitSphere (EuclideanSpace ℝ (Fin (d + 1)))),
      Nonempty
        (HomotopyGroup.Pi d
            (UnitSphere (EuclideanSpace ℝ (Fin (d + 1)))) x ≃*
          Multiplicative ℤ) := by
  letI : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  intro hinj x
  obtain ⟨e⟩ :=
    nonempty_diagonalSpherePi_mulEquiv_int_of_zpow_injective hd hinj
  exact ⟨(basepointMulEquiv (southPole d) x).symm.trans e⟩

/-- The preceding classification specialized to the dimensions occurring in
the challenge statement. -/
theorem nonempty_target_mulEquiv_int_of_zpow_injective
    {n : ℕ}
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1) :
    letI : Nonempty (Fin (n + 1)) := ⟨⟨0, by omega⟩⟩
    ∀ (hinj : Function.Injective
        (fun z : ℤ => (diagonalGeneratorClass (n + 1)) ^ z)),
      Nonempty
        (HomotopyGroup.Pi (n + 1)
            (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1) x ≃*
          Multiplicative ℤ) := by
  letI : Nonempty (Fin (n + 1)) := ⟨⟨0, by omega⟩⟩
  intro hinj
  exact nonempty_spherePi_mulEquiv_int_of_zpow_injective
    (d := n + 1) (by omega) hinj x

end StableAdams.ArithmeticFractureSquare.PontryaginThomDegree.SpherePi
