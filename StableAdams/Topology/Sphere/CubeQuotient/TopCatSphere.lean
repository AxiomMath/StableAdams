module

public import StableAdams.Topology.Sphere.CubeQuotient.NorthPole
public import StableAdams.Topology.Category.CGWH.Smash.Sphere
public import StableAdams.Topology.MappingSpace.CubicalSphere
import StableAdams.Tactic.Extensions

@[expose] public section

open Topology Metric
open StableAdams.ArithmeticFractureSquare.CompactTest StableAdams.ArithmeticFractureSquare.Serre StableAdams.AlgebraicPermutativeCategories

noncomputable section

namespace StableAdams.EvenPicardSpectrum.MayRectification

private def cubeQuotientIso (n : ℕ) : CubeSphere n ≃ₜ CubeQuot n where
  toFun := Quot.lift (Quotient.mk _) fun _ _ h ↦ Quotient.sound (Or.inr h)
  invFun := Quotient.lift (Quot.mk _) fun _ _ h ↦ h.elim (congrArg (Quot.mk _)) (fun h ↦ Quot.sound (r := sphereRel n) h)
  left_inv x := by induction x using Quot.ind; rfl
  right_inv x := by induction x using Quotient.ind; rfl
  continuous_toFun := continuous_quot_lift _ continuous_quot_mk
  continuous_invFun := continuous_quot_lift _ continuous_quot_mk

def cubeSphereEuclidean (n : ℕ) : CubeSphere (n + 1) ≃ₜ TopCat.sphere.{1} (n + 1) :=
  ((cubeQuotientIso (n + 1)).trans (euclidean_cube_quotient n).choose).trans
    Homeomorph.ulift.symm

theorem cubeSphereEuclidean_base (n : ℕ) :
    cubeSphereEuclidean n (sphereBase (n + 1)) = ULift.up (spherePole (n + 1)) := by
  apply congrArg ULift.up
  change ((cubeQuotientIso (n + 1)).trans (euclidean_cube_quotient n).choose)
    (sphereBase (n + 1)) = spherePole (n + 1)
  rw [Homeomorph.trans_apply]
  have hh : cubeQuotientIso (n + 1) (sphereBase (n + 1)) =
      Quotient.mk _ (cubeCorner (n + 1)) := rfl
  rw [hh]
  apply Subtype.ext
  exact (euclidean_cube_quotient n).choose_spec.2.1 (cubeCorner (n + 1))
    (cubeCorner_mem (n + 1))

end StableAdams.EvenPicardSpectrum.MayRectification
