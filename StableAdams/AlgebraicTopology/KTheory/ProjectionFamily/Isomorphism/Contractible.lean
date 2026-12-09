module

public import Mathlib.Topology.Homotopy.Contractible
public import StableAdams.AlgebraicTopology.KTheory.ProjectionFamily.Basic
import Mathlib.Tactic.Linter.HaveILetI
import Mathlib.Tactic.Measurability.Init
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.KTheory.ProjectionFamily.Isomorphism.OfHomotopy
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Unstabilized trivialization of finite projections over contractible spaces

Pull a finite projection family back along a contraction of a compact
contractible space to an arbitrary chosen point. The actual time-slice
polar-isomorphism theorem gives an unstabilized partial isometry from the
chosen constant projection to the family.
-/

noncomputable section

namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory

namespace ProjectionFamily

variable {X : Type*} [TopologicalSpace X] {n : ℕ}

/-- A constant finite projection family with the matrix value of a given
family at a chosen point. -/
def constantAt (p : ProjectionFamily X (Fin n)) (x₀ : X) :
    ProjectionFamily X (Fin n) where
  toFun _ := p x₀
  continuous_toFun := continuous_const
  isProjection _ := p.isStarProjection x₀

@[simp] theorem constantAt_apply (p : ProjectionFamily X (Fin n))
    (x₀ x : X) : p.constantAt x₀ x = p x₀ := rfl

/-- Every finite projection family over a compact contractible space is
actually isomorphic to its constant value at any chosen point, without
adding a stable full projection. -/
theorem nonempty_projectionIso_constantAt [CompactSpace X]
    [ContractibleSpace X]
    (p : ProjectionFamily X (Fin n)) (x₀ : X) :
    Nonempty (ProjectionIso (p.constantAt x₀) p) := by
  letI : Nonempty X := ⟨x₀⟩
  obtain ⟨y, hy⟩ := id_nullhomotopic X
  have hconst : (ContinuousMap.const X y).Homotopic
      (ContinuousMap.const X x₀) :=
    ContinuousMap.homotopic_const_iff.mpr
      (PathConnectedSpace.joined y x₀)
  obtain ⟨H⟩ := hy.trans hconst
  let H' : C(X × unitInterval, X) :=
    ⟨fun z => H (z.2, z.1),
      H.continuous.comp (continuous_snd.prodMk continuous_fst)⟩
  let P : ProjectionFamily (X × unitInterval) (Fin n) :=
    p.pullback H'
  have hzero : P.timeSlice 0 = p := by
    apply ProjectionFamily.ext
    intro x
    change p (H (0, x)) = p x
    exact congrArg p (H.map_zero_left x)
  have hone : P.timeSlice 1 = p.constantAt x₀ := by
    apply ProjectionFamily.ext
    intro x
    change p (H (1, x)) = p x₀
    exact congrArg p (H.map_one_left x)
  obtain ⟨e⟩ := P.timeSliceProjectionIso_zero_one
  rw [hzero, hone] at e
  exact ⟨e.symm⟩

end ProjectionFamily

end StableAdams.SphereKTheory.ComplexTopologicalKTheory
