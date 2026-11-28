module

public import StableAdams.Topology.Homotopy.Join.SuspensionParametrizedLift
public import StableAdams.AlgebraicTopology.KTheory.Clutching.TwoSphere.EquatorTransition
import Mathlib.Tactic.Measurability.Init
import StableAdams.AlgebraicTopology.KTheory.ProjectionFamily.Rotation.Endpoints
import StableAdams.AlgebraicTopology.KTheory.Clutching.TwoSphere.HomotopicTransitions
import StableAdams.Tactic.Extensions

@[expose] public section

set_option backward.privateInPublic true

/-!
# A continuous parametric loop projection on the literal two-sphere

The finite rotation projection associated to a continuous family of unitary
circle loops descends jointly in the parameter and the suspension coordinate.
The descended projection is transported to the literal Euclidean two-sphere.
-/

noncomputable section

namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.HemisphereStable

open StableAdams.SphereKTheory.ComplexTopologicalKTheory.Cofiber

variable {X : Type} [TopologicalSpace X]
variable {N : ℕ}

private def parametricLoopRotationRaw
    (U : C(X × CircleOne, UnitaryMatrices N)) :
    C(X × (unitInterval × CircleOne), Matrix (Fin (N + N)) (Fin (N + N)) ℂ) := by
  let R := rotationFamily (UnitaryMatrices.toFullProjectionIso U)
  refine ⟨fun p => R ((p.1, p.2.2), p.2.1), ?_⟩
  exact R.continuous.comp
    ((continuous_fst.prodMk continuous_snd.snd).prodMk continuous_snd.fst)

private theorem parametricLoopRotationRaw_respects
    (U : C(X × CircleOne, UnitaryMatrices N))
    (x : X) (a b : unitInterval × CircleOne)
    (h : Suspension.Rel CircleOne a b) :
    parametricLoopRotationRaw U (x, a) =
      parametricLoopRotationRaw U (x, b) := by
  obtain ⟨ht, hc⟩ := h
  change a.1 = b.1 at ht
  rcases hc with hzero | hone | hu
  · have hbzero : b.1 = 0 := ht ▸ hzero
    rw [show a = (a.1, a.2) by rfl, hzero,
      show b = (b.1, b.2) by rfl, hbzero]
    change rotationFamily (UnitaryMatrices.toFullProjectionIso U)
      ((x, a.2), 0) =
      rotationFamily (UnitaryMatrices.toFullProjectionIso U)
        ((x, b.2), 0)
    rw [rotationFamily_zero, rotationFamily_zero]
    simp only [fullFamily_apply]
  · have hbone : b.1 = 1 := ht ▸ hone
    rw [show a = (a.1, a.2) by rfl, hone,
      show b = (b.1, b.2) by rfl, hbone]
    change rotationFamily (UnitaryMatrices.toFullProjectionIso U)
      ((x, a.2), 1) =
      rotationFamily (UnitaryMatrices.toFullProjectionIso U)
        ((x, b.2), 1)
    rw [rotationFamily_one, rotationFamily_one]
    simp only [fullFamily_apply]
  · rcases a with ⟨ta, ua⟩
    rcases b with ⟨tb, ub⟩
    dsimp at ht hu ⊢
    subst tb
    subst ub
    rfl

variable [LocallyCompactSpace X]

/-- An arbitrary continuous family of finite unitary loops produces a
continuous family of Hermitian projections on the literal suspension. -/
def parametricLoopSuspensionProjection
    (U : C(X × CircleOne, UnitaryMatrices N)) :
    ProjectionFamily (X × Suspension CircleOne) (Fin (N + N)) where
  toFun p := Suspension.liftParam (parametricLoopRotationRaw U)
    (parametricLoopRotationRaw_respects U) p
  continuous_toFun :=
    (Suspension.liftParam (parametricLoopRotationRaw U)
      (parametricLoopRotationRaw_respects U)).continuous
  isProjection p := by
    rcases p with ⟨x, s⟩
    obtain ⟨t, u, hs⟩ := Suspension.exists_rep s
    rw [hs]
    change IsStarProjection
      (rotationFamily (UnitaryMatrices.toFullProjectionIso U) ((x, u), t))
    exact (rotationFamily (UnitaryMatrices.toFullProjectionIso U)).isProjection ((x, u), t)

/-- The parametric projection on the benchmark's literal Euclidean S². -/
def parametricLoopSphereProjection
    (U : C(X × CircleOne, UnitaryMatrices N)) :
    ProjectionFamily (X × SphereTwo) (Fin (N + N)) :=
  (parametricLoopSuspensionProjection U).pullback
    ⟨fun p => (p.1,
        (StableAdams.SphereKTheory.HopfExactCharacteristicPair.targetHomeomorph 2
          (by norm_num)).symm p.2),
      continuous_fst.prodMk
        ((StableAdams.SphereKTheory.HopfExactCharacteristicPair.targetHomeomorph 2
          (by norm_num)).symm.continuous.comp continuous_snd)⟩

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.HemisphereStable
