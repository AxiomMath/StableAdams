module

public import StableAdams.AlgebraicTopology.KTheory.BottPeriodicity.ExternalProduct.Basic
public import StableAdams.AlgebraicTopology.KTheory.BottPeriodicity.ClutchingFormula.Laurent.PolarReduction
public import StableAdams.AlgebraicTopology.KTheory.BottPeriodicity.ClutchingFormula.LinearPencil.RieszAffinePath
public import StableAdams.AlgebraicTopology.KTheory.BottPeriodicity.SpectralClass.LinearPencil.HomotopyInvariance
public import StableAdams.AlgebraicTopology.KTheory.K0.Product.CommRing
import Mathlib.MeasureTheory.Covering.Besicovitch
import StableAdams.AlgebraicTopology.KTheory.BottPeriodicity.ClutchingFormula.ConstantLeftFactor
import StableAdams.AlgebraicTopology.KTheory.BottPeriodicity.ClutchingFormula.LinearPencil.RieszExternalProduct
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Adjointed clutch equation for an arbitrary invertible affine matrix pencil

Factor `zL+K` as `(L+K) · (1+(z-1)A)`, remove the parameter-dependent
constant factor from its actual clutch class, and apply the normalized
Riesz/Bott equation to `A`.
-/

noncomputable section
namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottPencil

open StableAdams.SphereKTheory.ComplexTopologicalKTheory
open StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottExternal
open StableAdams.SphereKTheory.ComplexTopologicalKTheory.Cofiber
open StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottLaurent
open StableAdams.SphereKTheory.ComplexTopologicalKTheory.HemisphereStable
open StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory
open scoped Matrix.Norms.Operator

variable {X : Type} [TopologicalSpace X] {n : ℕ}

/-- The actual complex-circle boundary of an affine matrix pencil. -/
def affinePencilCircleLoop
    (L K : C(X, Matrix (Fin n) (Fin n) ℂ)) :
    C(X × Circle, Matrix (Fin n) (Fin n) ℂ) :=
  ⟨fun p => (p.2 : ℂ) • L p.1 + K p.1,
    ((continuous_subtype_val.comp continuous_snd).smul
      (L.continuous.comp continuous_fst)).add
      (K.continuous.comp continuous_fst)⟩

/-- The normalized pencil on the same complex circle. -/
def normalizedPencilCircleLoop
    (A : C(X, Matrix (Fin n) (Fin n) ℂ)) :
    C(X × Circle, Matrix (Fin n) (Fin n) ℂ) :=
  ⟨fun p => normalizedPencilFamily X A (p.1, (p.2 : ℂ)),
    (normalizedPencilFamily X A).continuous.comp
      (continuous_fst.prodMk
        (continuous_subtype_val.comp continuous_snd))⟩

/-- The normalized coefficient has an invertible circle boundary whenever
its original affine pencil does. -/
theorem normalizedPencilCircleLoop_isUnit
    (L K : C(X, Matrix (Fin n) (Fin n) ℂ))
    (h1 : ∀ x, IsUnit (L x + K x))
    (hcircle : ∀ p : X × Circle, IsUnit (affinePencilCircleLoop L K p))
    (p : X × Circle) :
    IsUnit (normalizedPencilCircleLoop
      (normalizedPencilCoefficientFamily X L K h1) p) := by
  change IsUnit (normalizedPencilFamily X
    (normalizedPencilCoefficientFamily X L K h1) (p.1, (p.2 : ℂ)))
  exact (affinePencilFamily_isUnit_iff X L K h1
    (p.1, (p.2 : ℂ))).mp (hcircle p)

/-- The genuine affine loop factors by a circle-independent matrix family. -/
theorem affinePencilCircleLoop_factor
    (L K : C(X, Matrix (Fin n) (Fin n) ℂ))
    (h1 : ∀ x, IsUnit (L x + K x))
    (p : X × Circle) :
    affinePencilCircleLoop L K p =
      (L p.1 + K p.1) *
        normalizedPencilCircleLoop
          (normalizedPencilCoefficientFamily X L K h1) p := by
  exact affinePencilFamily_factor X L K h1 (p.1, (p.2 : ℂ))

/-- The transported normalized polar loop is the existing literal
sphere-circle normalized pencil loop. -/
theorem normalizedPencilCircleLoop_polar
    (A : C(X, Matrix (Fin n) (Fin n) ℂ))
    (h : ∀ p : X × Circle,
      IsUnit (1 + ((p.2 : ℂ) - 1) • A p.1)) :
    matrixLoopPolarOnCircleOne (normalizedPencilCircleLoop A)
      (fun p => h p) = normalizedPencilPolarLoop A h := by
  rfl

variable [LocallyCompactSpace X] [CompactSpace X]

/-- The reduced actual adjointed polar-clutch class of `zL+K` equals the
external Bott class of the normalized nonnormal Riesz spectral cycle. -/
theorem affinePencilAdjointPolarClutch_reducedKZero
    (L K : C(X, Matrix (Fin n) (Fin n) ℂ))
    (h1 : ∀ x, IsUnit (L x + K x))
    (hcircle : ∀ p : X × Circle, IsUnit (affinePencilCircleLoop L K p)) :
    (parametricLoopSphereProjection
      (parametricUnitaryAdjointLoop
        (matrixLoopPolarOnCircleOne (affinePencilCircleLoop L K) hcircle))).toKZero -
      (fullFamily (X × SphereTwo) n).toKZero =
    bottExternalTransform X
      (parametricPencilSpectralKZero X
        (normalizedPencilCoefficientFamily X L K h1)
        (normalizedPencilCircleLoop_isUnit L K h1 hcircle)) := by
  let A := normalizedPencilCoefficientFamily X L K h1
  let F := normalizedPencilCircleLoop A
  have hF : ∀ p : X × Circle, IsUnit (F p) :=
    normalizedPencilCircleLoop_isUnit L K h1 hcircle
  have hfactor : ∀ p : X × Circle,
      affinePencilCircleLoop L K p = (L p.1 + K p.1) * F p :=
    affinePencilCircleLoop_factor L K h1
  have hclutch := matrixLoopPolar_leftConstant_toKZero (L + K) h1 F
    (affinePencilCircleLoop L K) hF hfactor hcircle
  rw [hclutch]
  change (parametricLoopSphereProjection
      (parametricUnitaryAdjointLoop
        (matrixLoopPolarOnCircleOne F hF))).toKZero -
      (fullFamily (X × SphereTwo) n).toKZero = _
  rw [normalizedPencilCircleLoop_polar A hF]
  exact parametricPencilRieszAdjointPolarLoop_reducedKZero_spectral A hF

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottPencil
