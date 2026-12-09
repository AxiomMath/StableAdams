module

public import StableAdams.Topology.Circle.PeriodQuotient
public import StableAdams.Topology.Algebra.UnitaryGroup.ProjectionStabilizerPath
public import StableAdams.AlgebraicTopology.KTheory.ProjectionFamily.Basic
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Measurability.Init
import StableAdams.AlgebraicTopology.KTheory.Sphere.Circle.EndpointUnitary
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Endpoint correction and descent for finite projection isomorphisms

An interval isomorphism into a constant projection can be corrected at its
two endpoints by a path in the finite unitary stabilizer. The corrected
matrix then descends along the full-period quotient onto the circle.
-/

noncomputable section

namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.CircleKZero

open Matrix
open scoped Matrix

/-- Rescale the full period linearly to the unit interval. -/
def periodUnitParam : C(PeriodInterval, unitInterval) where
  toFun t := ⟨t.1 / (2 * Real.pi),
    unitInterval.div_mem t.property.1 (by positivity) t.property.2⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact continuous_subtype_val.div_const _

@[simp] theorem periodUnitParam_start : periodUnitParam periodStart = 0 := by
  apply Subtype.ext
  simp [periodUnitParam, periodStart]

@[simp] theorem periodUnitParam_end : periodUnitParam periodEnd = 1 := by
  apply Subtype.ext
  have hne : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  simp [periodUnitParam, periodEnd, hne]

/-- An interval projection isomorphism into a constant family can be made
endpoint-matched when its source agrees with the target at the basepoint. -/
theorem periodicizeProjectionIso {n : ℕ}
    (p q : ProjectionFamily Circle (Fin n))
    (hq : ∀ z : Circle, q z = q 1)
    (hpq : p 1 = q 1)
    (e : ProjectionIso (ProjectionFamily.pullback fullPeriodExp p)
      (ProjectionFamily.pullback fullPeriodExp q)) :
    ∃ e' : ProjectionIso (ProjectionFamily.pullback fullPeriodExp p)
      (ProjectionFamily.pullback fullPeriodExp q),
      e'.hom periodStart = e'.hom periodEnd := by
  let R : Matrix (Fin n) (Fin n) ℂ := q 1
  have hR : IsStarProjection R := q.isStarProjection 1
  have hq_t (t : PeriodInterval) :
      ProjectionFamily.pullback fullPeriodExp q t = R := by
    change q (fullPeriodExp t) = q 1
    exact hq _
  have hp₀ : ProjectionFamily.pullback fullPeriodExp p periodStart = R := by
    simpa [R] using hpq
  have hp₁ : ProjectionFamily.pullback fullPeriodExp p periodEnd = R := by
    simpa [R] using hpq
  obtain ⟨U, hU⟩ := endpointCorrectionUnitary R
    (e.hom periodStart) (e.hom periodEnd) hR
    (by simpa only [hp₀] using e.adjoint_mul periodStart)
    (by simpa only [hq_t] using e.mul_adjoint periodStart)
    (by simpa only [hp₁] using e.adjoint_mul periodEnd)
    (by simpa only [hq_t] using e.mul_adjoint periodEnd)
  obtain ⟨γ⟩ := unitaryCentralizer_joined R hR U
  let W (t : PeriodInterval) : UnitaryCentralizer R := γ (periodUnitParam t)
  have hWcont : Continuous (fun t : PeriodInterval => (W t).1) :=
    continuous_subtype_val.comp (γ.continuous.comp periodUnitParam.continuous)
  have hW₀ : W periodStart = unitaryCentralizerOne R := by
    dsimp [W]
    rw [periodUnitParam_start, γ.source]
  have hW₁ : W periodEnd = U := by
    dsimp [W]
    rw [periodUnitParam_end, γ.target]
  let e' : ProjectionIso (ProjectionFamily.pullback fullPeriodExp p)
      (ProjectionFamily.pullback fullPeriodExp q) := {
    hom := fun t => (W t).1 * e.hom t
    continuous_hom := hWcont.matrix_mul e.continuous_hom
    adjoint_mul := by
      intro t
      calc
        ((W t).1 * e.hom t)ᴴ * ((W t).1 * e.hom t) =
            (e.hom t)ᴴ * ((W t).1ᴴ * (W t).1) * e.hom t := by
              simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
        _ = (e.hom t)ᴴ * e.hom t := by rw [(W t).2.1]; simp
        _ = _ := e.adjoint_mul t
    mul_adjoint := by
      intro t
      calc
        ((W t).1 * e.hom t) * ((W t).1 * e.hom t)ᴴ =
            (W t).1 * (e.hom t * (e.hom t)ᴴ) * (W t).1ᴴ := by
              simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
        _ = (W t).1 * R * (W t).1ᴴ := by rw [e.mul_adjoint t, hq_t]
        _ = R := by
          rw [(W t).2.2.2, Matrix.mul_assoc,
            (W t).2.2.1, Matrix.mul_one]
        _ = _ := (hq_t t).symm
  }
  refine ⟨e', ?_⟩
  change (W periodStart).1 * e.hom periodStart =
    (W periodEnd).1 * e.hom periodEnd
  rw [hW₀, hW₁]
  simpa [unitaryCentralizerOne] using hU.symm

/-- Descend an endpoint-matched interval isomorphism along the full-period
quotient map. -/
def descendProjectionIso {m n : ℕ}
    {p : ProjectionFamily Circle (Fin m)}
    {q : ProjectionFamily Circle (Fin n)}
    (e : ProjectionIso (ProjectionFamily.pullback fullPeriodExp p)
      (ProjectionFamily.pullback fullPeriodExp q))
    (h : e.hom periodStart = e.hom periodEnd) : ProjectionIso p q := by
  let g : C(PeriodInterval, Matrix (Fin n) (Fin m) ℂ) :=
    ⟨e.hom, e.continuous_hom⟩
  let H : C(Circle, Matrix (Fin n) (Fin m) ℂ) := descendFullPeriod g h
  have hH (t : PeriodInterval) : H (fullPeriodExp t) = e.hom t := by
    exact DFunLike.congr_fun (descendFullPeriod_comp g h) t
  refine ⟨H, H.continuous, ?_, ?_⟩
  · intro z
    obtain ⟨t, rfl⟩ := fullPeriodExp_surjective z
    rw [hH]
    exact e.adjoint_mul t
  · intro z
    obtain ⟨t, rfl⟩ := fullPeriodExp_surjective z
    rw [hH]
    exact e.mul_adjoint t

/-- A finite stable interval isomorphism to a basepoint-constant family
induces a genuine isomorphism over the circle. -/
theorem circleProjectionIso_of_interval {n : ℕ}
    (p q : ProjectionFamily Circle (Fin n))
    (hq : ∀ z : Circle, q z = q 1)
    (hpq : p 1 = q 1)
    (e : ProjectionIso (ProjectionFamily.pullback fullPeriodExp p)
      (ProjectionFamily.pullback fullPeriodExp q)) :
    Nonempty (ProjectionIso p q) := by
  obtain ⟨e', he'⟩ := periodicizeProjectionIso p q hq hpq e
  exact ⟨descendProjectionIso e' he'⟩

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.CircleKZero
