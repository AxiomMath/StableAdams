module

public import StableAdams.AlgebraicTopology.RationalHomotopy.OddSphere.EilenbergMacLaneModel
import StableAdams.Tactic.Extensions

@[expose] public section

set_option autoImplicit false
open scoped Topology.Homotopy
noncomputable section

namespace StableAdams.OddSphereHomotopyType.Rational

def loopMap {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (x : X) : C(Path x x, Path (f x) (f x)) :=
  ⟨fun γ => γ.map f.continuous, by
    refine continuous_induced_rng.2 ?_
    exact (ContinuousMap.continuous_postcomp f).comp continuous_induced_dom⟩

@[simp] theorem loopMap_refl {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (x : X) : loopMap f x (Path.refl x) = Path.refl (f x) := rfl

theorem loopMap_shift {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (x : X) (j : ℕ)
    (a : HomotopyGroup.Pi (j + 1) (Path x x) (Path.refl x)) :
    HomotopyGroup.pathLoopSpaceMulEquiv j
      (HomotopyGroup.map (loopMap f x) (loopMap_refl f x) a) =
    HomotopyGroup.map f rfl (HomotopyGroup.pathLoopSpaceMulEquiv j a) :=
  f.pathLoopSpaceMulEquiv_map rfl (loopMap f x) (fun _ _ => rfl) j a

theorem loopMap_pi_bijective {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (x : X) (j : ℕ)
    (h : Function.Bijective (HomotopyGroup.map (N := Fin (j + 2)) f (rfl : f x = f x))) :
    Function.Bijective (HomotopyGroup.map (N := Fin (j + 1))
      (loopMap f x) (loopMap_refl f x)) := by
  constructor
  · intro a b hab
    apply (HomotopyGroup.pathLoopSpaceMulEquiv j).injective
    apply h.1
    rw [← loopMap_shift, ← loopMap_shift, hab]
  · intro b
    obtain ⟨a, ha⟩ := h.2 (HomotopyGroup.pathLoopSpaceMulEquiv j b)
    refine ⟨(HomotopyGroup.pathLoopSpaceMulEquiv j).symm a, ?_⟩
    apply (HomotopyGroup.pathLoopSpaceMulEquiv j).injective
    simpa only [loopMap_shift, MulEquiv.apply_symm_apply] using ha

theorem nativeLoop_pi_bijective (n j : ℕ) (hjn : j + 2 ≤ n)
    (x : StableAdams.SphereKTheory.EuclideanUnitSphere.Sphere n) :
    Function.Bijective (HomotopyGroup.map (N := Fin (j + 1))
      (loopMap (EM.SpherePostnikovSection.incl n) x) (loopMap_refl _ _)) :=
  loopMap_pi_bijective _ _ j (EM.SpherePostnikovSection.piMap_incl_bijective n (j + 2) hjn x)

end StableAdams.OddSphereHomotopyType.Rational
