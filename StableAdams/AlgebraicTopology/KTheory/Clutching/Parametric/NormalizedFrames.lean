module

public import StableAdams.AlgebraicTopology.KTheory.ProjectionFamily.Isomorphism.SliceNormalization
public import StableAdams.AlgebraicTopology.KTheory.Clutching.Parametric.HemisphereFrames
import Mathlib.Tactic.Measurability.Init
import Mathlib.Tactic.TypeStar
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Parameterized hemisphere frames normalized at one equator slice

Both hemisphere projection isomorphisms can be normalized at the same
selected equator point. Their restrictions there become the identity
partial isometry on the common projection over `X`, without choosing a
basis or assuming its rank is globally constant.
-/

noncomputable section
namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.HemisphereStable

variable {X : Type*} [TopologicalSpace X] {n : ℕ}

/-- Normalize an upper-hemisphere frame at the chosen equator point. -/
def normalizeUpperFrame
    (Q : ProjectionFamily (X × SphereTwo) (Fin n)) (z : Equator)
    (e : ProjectionIso
      (Q.pullback (parametricUpperInclusion X))
      ((Q.pullback (parametricEquatorSlice X z)).pullback
        (ProjectionFamily.parameterFirst (X := X) (Y := Upper)))) :
    ProjectionIso
      (Q.pullback (parametricUpperInclusion X))
      ((Q.pullback (parametricEquatorSlice X z)).pullback
        (ProjectionFamily.parameterFirst (X := X) (Y := Upper))) :=
  ProjectionIso.normalizeAtParameterSlice (equatorToUpper z)
    (by intro x; rfl) e

/-- The normalized upper frame is the identity partial isometry on the
common slice projection. -/
theorem normalizeUpperFrame_basepoint
    (Q : ProjectionFamily (X × SphereTwo) (Fin n)) (z : Equator)
    (e : ProjectionIso
      (Q.pullback (parametricUpperInclusion X))
      ((Q.pullback (parametricEquatorSlice X z)).pullback
        (ProjectionFamily.parameterFirst (X := X) (Y := Upper))))
    (x : X) :
    (normalizeUpperFrame Q z e).hom (x, equatorToUpper z) =
      (Q.pullback (parametricEquatorSlice X z)) x := by
  exact ProjectionIso.normalizeAtParameterSlice_apply_basepoint
    (equatorToUpper z) (by intro x; rfl) e x

/-- Normalize a lower-hemisphere frame at the same equator point. -/
def normalizeLowerFrame
    (Q : ProjectionFamily (X × SphereTwo) (Fin n)) (z : Equator)
    (e : ProjectionIso
      (Q.pullback (parametricLowerInclusion X))
      ((Q.pullback (parametricEquatorSlice X z)).pullback
        (ProjectionFamily.parameterFirst (X := X) (Y := Lower)))) :
    ProjectionIso
      (Q.pullback (parametricLowerInclusion X))
      ((Q.pullback (parametricEquatorSlice X z)).pullback
        (ProjectionFamily.parameterFirst (X := X) (Y := Lower))) :=
  ProjectionIso.normalizeAtParameterSlice (equatorToLower z)
    (by intro x; rfl) e

/-- The normalized lower frame has the same identity restriction. -/
theorem normalizeLowerFrame_basepoint
    (Q : ProjectionFamily (X × SphereTwo) (Fin n)) (z : Equator)
    (e : ProjectionIso
      (Q.pullback (parametricLowerInclusion X))
      ((Q.pullback (parametricEquatorSlice X z)).pullback
        (ProjectionFamily.parameterFirst (X := X) (Y := Lower))))
    (x : X) :
    (normalizeLowerFrame Q z e).hom (x, equatorToLower z) =
      (Q.pullback (parametricEquatorSlice X z)) x := by
  exact ProjectionIso.normalizeAtParameterSlice_apply_basepoint
    (equatorToLower z) (by intro x; rfl) e x

/-- A pair of hemisphere frames with identity values at the same selected
slice projection. -/
structure NormalizedParametricFrames
    (Q : ProjectionFamily (X × SphereTwo) (Fin n)) (z : Equator) where
  upper : ProjectionIso
    (Q.pullback (parametricUpperInclusion X))
    ((Q.pullback (parametricEquatorSlice X z)).pullback
      (ProjectionFamily.parameterFirst (X := X) (Y := Upper)))
  lower : ProjectionIso
    (Q.pullback (parametricLowerInclusion X))
    ((Q.pullback (parametricEquatorSlice X z)).pullback
      (ProjectionFamily.parameterFirst (X := X) (Y := Lower)))
  upper_basepoint : ∀ x : X,
    upper.hom (x, equatorToUpper z) =
      (Q.pullback (parametricEquatorSlice X z)) x
  lower_basepoint : ∀ x : X,
    lower.hom (x, equatorToLower z) =
      (Q.pullback (parametricEquatorSlice X z)) x

/-- Every finite projection over a compact parameter space times the
literal two-sphere admits two such normalized hemisphere frames. -/
theorem nonempty_normalizedParametricFrames
    [CompactSpace X]
    (Q : ProjectionFamily (X × SphereTwo) (Fin n)) (z : Equator) :
    Nonempty (NormalizedParametricFrames Q z) := by
  obtain ⟨eU⟩ := nonempty_upperProjectionIso_equatorSlice Q z
  obtain ⟨eL⟩ := nonempty_lowerProjectionIso_equatorSlice Q z
  exact ⟨{
    upper := normalizeUpperFrame Q z eU
    lower := normalizeLowerFrame Q z eL
    upper_basepoint := normalizeUpperFrame_basepoint Q z eU
    lower_basepoint := normalizeLowerFrame_basepoint Q z eL
  }⟩

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.HemisphereStable
