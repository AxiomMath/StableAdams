module

public import StableAdams.AlgebraicTopology.KTheory.BottPeriodicity.Sphere.RankKernel
public import StableAdams.AlgebraicTopology.KTheory.BottPeriodicity.Sphere.EuclideanSphere
import StableAdams.Tactic.Extensions

@[expose] public section

noncomputable section

open StableAdams.ConnectiveComplexKTheory.KGeom StableAdams.ArithmeticFractureSquare.ClassicalAdams
open StableAdams.ArithmeticFractureSquare.ClassicalAdams.Stable StableAdams.ProjectionKZeroComparison StableAdams.BottProductSplitting
open StableAdams.SphereKTheory.ComplexTopologicalKTheory StableAdams.SphereKTheory.ComplexTopologicalKTheory.Cofiber
open StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottExternal

namespace StableAdams.SphereBottPeriodicity

def sphereNative (m : ℕ) (hm : 0 < m) :
    ReducedKZeroSpace (Sphere m) (spherePoint m) ≃+ redK (Sphere m) := by
  letI := spherePreconnected m hm
  exact nativeReducedEquiv (spherePoint m)

theorem sphereNative_apply (m : ℕ) (hm : 0 < m)
    (z : ReducedKZeroSpace (Sphere m) (spherePoint m)) :
    (sphereNative m hm z : KZeroS (Sphere m)) =
      (letI := spherePreconnected m hm; theta (spherePoint m) z.1) := rfl

def nativeSphereStep (m : ℕ) (hm : 0 < m) : redK (Sphere m) ≃+ redK (Sphere (m + 2)) :=
  (sphereNative m hm).symm.trans ((sphereBottStep m hm).trans (sphereNative (m + 2) (by omega)))

end StableAdams.SphereBottPeriodicity
