module

public import StableAdams.AlgebraicTopology.KTheory.BottPeriodicity.ExternalProduct.SplittingMap
public import StableAdams.AlgebraicTopology.KTheory.BottPeriodicity.BottLineTransition.AnchoredLineFrames
public import StableAdams.AlgebraicTopology.KTheory.Clutching.TransitionIndex.Hom
import Mathlib.MeasureTheory.Covering.Besicovitch
import StableAdams.AlgebraicTopology.KTheory.BottPeriodicity.ExternalProduct.ProjectionFormula
import StableAdams.AlgebraicTopology.KTheory.K0.Space.ProjectionFamilyOfCycle
import StableAdams.AlgebraicTopology.KTheory.Clutching.TransitionIndex.HomBottTensor
import StableAdams.Tactic.Extensions

@[expose] public section

noncomputable section
namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.HemisphereStable

open StableAdams.SphereKTheory.ComplexTopologicalKTheory
open StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory
open StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottExternal
open StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottLineTensorTransition

variable {X : Type} [TopologicalSpace X] [T35Space X] [CompactSpace X]

/-- The signed transition index is the candidate second coordinate
of the inverse Bott splitting. -/
def signedCanonicalIndexHom :
    KZeroSpace (X × SphereTwo) →+ KZeroSpace X where
  toFun c := -canonicalParametricTransitionIndexHom positiveBottAnchor c
  map_zero' := by simp
  map_add' a b := by
    change -(canonicalParametricTransitionIndexHom positiveBottAnchor (a + b)) =
      -(canonicalParametricTransitionIndexHom positiveBottAnchor a) +
        -(canonicalParametricTransitionIndexHom positiveBottAnchor b)
    rw [map_add]
    abel

/-- Its value on the actual external Bott product of one projection class. -/
theorem signedCanonicalIndexHom_bottExternal_projection {n : ℕ}
    (P : ProjectionFamily X (Fin n)) :
    signedCanonicalIndexHom (bottExternalTransform X P.toKZero) =
      P.toKZero := by
  rw [bottExternalTransform_projection]
  change -(canonicalParametricTransitionIndexHom positiveBottAnchor
      ((positiveBottTensorFamily P).toKZero -
        (P.pullback (first X)).toKZero)) = P.toKZero
  rw [map_sub, canonicalParametricTransitionIndexHom_positiveBottTensor,
    canonicalParametricTransitionIndexHom_firstPullback]
  simp

/-- Equality on every finite cycle extends the first Bott composite
to every virtual projection-cycle class. -/
theorem signedCanonicalIndexHom_bottExternal (a : KZeroSpace X) :
    signedCanonicalIndexHom (bottExternalTransform X a) = a := by
  have h : (signedCanonicalIndexHom (X := X)).comp (bottExternalTransform X) =
      AddMonoidHom.id (KZeroSpace X) := by
    apply KZero.hom_ext
    intro c
    let P := ProjectionFamily.ofMatrixSection c.proj c.isProj
    have hp : P.toCycle = c := ProjectionFamily.toCycle_ofMatrixSection c
    rw [← hp]
    exact signedCanonicalIndexHom_bottExternal_projection P
  exact DFunLike.congr_fun h a

/-- The signed transition index vanishes on every first-factor pullback. -/
theorem signedCanonicalIndexHom_first (a : KZeroSpace X) :
    signedCanonicalIndexHom (KZeroSpace.map (first X) a) = 0 := by
  have h : (signedCanonicalIndexHom (X := X)).comp (KZeroSpace.map (first X)) =
      0 := by
    apply KZero.hom_ext
    intro c
    let P := ProjectionFamily.ofMatrixSection c.proj c.isProj
    have hp : P.toCycle = c := ProjectionFamily.toCycle_ofMatrixSection c
    rw [← hp]
    change signedCanonicalIndexHom (KZeroSpace.map (first X) P.toKZero) = 0
    rw [← ProjectionFamily.toKZero_pullback (first X) P]
    change -(canonicalParametricTransitionIndexHom positiveBottAnchor
      (P.pullback (first X)).toKZero) = 0
    rw [canonicalParametricTransitionIndexHom_firstPullback]
    simp
  exact DFunLike.congr_fun h a

/-- The actual inverse pair candidate uses the north-pole restriction and
the signed finite transition index. -/
def bottSplittingInverseCandidate :
    KZeroSpace (X × SphereTwo) →+ (KZeroSpace X × KZeroSpace X) where
  toFun c := (KZeroSpace.map (northSlice X) c, signedCanonicalIndexHom c)
  map_zero' := by simp
  map_add' a b := by simp

/-- The candidate inverse recovers both inputs of the actual external
Bott splitting map for every virtual pair. -/
theorem bottSplittingInverseCandidate_forward (a b : KZeroSpace X) :
    bottSplittingInverseCandidate (bottSplittingForward X (a,b)) = (a,b) := by
  apply Prod.ext
  · exact northSlice_bottSplittingForward X a b
  · change signedCanonicalIndexHom
        (KZeroSpace.map (first X) a + bottExternalTransform X b) = b
    rw [map_add, signedCanonicalIndexHom_first, signedCanonicalIndexHom_bottExternal]
    simp

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.HemisphereStable
