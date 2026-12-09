module

public import StableAdams.AlgebraicTopology.KTheory.K0.MurrayVonNeumann.AdditiveCharacteristic
public import StableAdams.AlgebraicTopology.KTheory.K0.Product.CommRing
public import StableAdams.AlgebraicTopology.KTheory.Clutching.TransitionIndex.Basic
import Mathlib.MeasureTheory.Covering.Besicovitch
import StableAdams.AlgebraicTopology.KTheory.ProjectionFamily.Isomorphism.OfMurrayVonNeumann
import StableAdams.AlgebraicTopology.KTheory.K0.Space.ProjectionFamilyOfCycle
import StableAdams.AlgebraicTopology.KTheory.Clutching.TransitionIndex.Additivity
import StableAdams.AlgebraicTopology.KTheory.Clutching.TransitionIndex.Zero
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Conditional descent of the finite parametric transition index

Block additivity and zero normalization are proved. The remaining geometric
input for descent is invariance under an arbitrary rectangular finite
projection isomorphism over the parameter space times the metric two-sphere.
Given exactly that premise, the full stable cycle relation and its
Grothendieck completion are handled here.
-/

noncomputable section
namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.HemisphereStable

open StableAdams.SphereKTheory.ComplexTopologicalKTheory
open StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory

variable {X : Type} [TopologicalSpace X] [T35Space X] [CompactSpace X]

/-- The explicit remaining invariance statement for the canonical finite
transition index. It includes changes of ambient matrix size. -/
def CanonicalIndexIsoInvariant (z : Equator) : Prop :=
  ∀ {m n : ℕ}
    {P : ProjectionFamily (X × SphereTwo) (Fin m)}
    {Q : ProjectionFamily (X × SphereTwo) (Fin n)}
    (_e : ProjectionIso P Q),
      canonicalParametricTransitionIndex P z =
        canonicalParametricTransitionIndex Q z

/-- The finite transition index applied to the continuous projection family
presented by an actual projection cycle. -/
def canonicalCycleTransitionIndex (z : Equator)
    (c : KTheory.Cycle C(X × SphereTwo, ℂ)) : KZeroSpace X :=
  canonicalParametricTransitionIndex
    (ProjectionFamily.ofMatrixSection c.proj c.isProj) z

/-- Under the stated finite ProjectionIso invariance premise, the canonical
index respects zero, block addition, and every generating cycle move. -/
def canonicalCycleAdditiveCharacteristic (z : Equator)
    (hiso : CanonicalIndexIsoInvariant (X := X) z) :
    CycleAdditiveCharacteristic C(X × SphereTwo, ℂ) (KZeroSpace X) where
  value := canonicalCycleTransitionIndex z
  zero := by
    change canonicalParametricTransitionIndex
      (ProjectionFamily.ofMatrixSection
        (0 : Matrix (Fin 0) (Fin 0) C(X × SphereTwo, ℂ))
        (IsStarProjection.zero _)) z = 0
    have hzero : ProjectionFamily.ofMatrixSection
        (0 : Matrix (Fin 0) (Fin 0) C(X × SphereTwo, ℂ))
        (IsStarProjection.zero _) =
          ProjectionFamily.zero (X × SphereTwo) (Fin 0) := by
      apply ProjectionFamily.ext
      intro y
      ext i j
      exact Fin.elim0 i
    rw [hzero]
    exact canonicalParametricTransitionIndex_zero (X := X) 0 z
  add := by
    intro a b
    let P := ProjectionFamily.ofMatrixSection a.proj a.isProj
    let Q := ProjectionFamily.ofMatrixSection b.proj b.isProj
    have ha : P.toCycle = a := ProjectionFamily.toCycle_ofMatrixSection a
    have hb : Q.toCycle = b := ProjectionFamily.toCycle_ofMatrixSection b
    have hc : (P.blockDirectSum Q).toCycle = a + b := by
      rw [ProjectionFamily.toCycle_blockDirectSum, ha, hb]
    change canonicalCycleTransitionIndex z (a + b) =
      canonicalCycleTransitionIndex z a + canonicalCycleTransitionIndex z b
    calc
      canonicalCycleTransitionIndex z (a + b) =
          canonicalCycleTransitionIndex z (P.blockDirectSum Q).toCycle := by
        rw [hc]
      _ = canonicalParametricTransitionIndex (P.blockDirectSum Q) z := by
        change canonicalParametricTransitionIndex
          (ProjectionFamily.ofMatrixSection
            (P.blockDirectSum Q).toMatrixSection
            (P.blockDirectSum Q).isStarProjection_toMatrixSection) z = _
        rw [ProjectionFamily.ofMatrixSection_toMatrixSection]
      _ = canonicalParametricTransitionIndex P z +
            canonicalParametricTransitionIndex Q z :=
        canonicalParametricTransitionIndex_blockDirectSum P Q z
      _ = canonicalCycleTransitionIndex z a +
            canonicalCycleTransitionIndex z b := by
        rfl
  step := by
    intro a b hab
    let P := ProjectionFamily.ofMatrixSection a.proj a.isProj
    let Q := ProjectionFamily.ofMatrixSection b.proj b.isProj
    have ha : P.toCycle = a := ProjectionFamily.toCycle_ofMatrixSection a
    have hb : Q.toCycle = b := ProjectionFamily.toCycle_ofMatrixSection b
    have hrel : Cycle.Rel P.toCycle Q.toCycle := by
      rw [ha, hb]
      exact Cycle.rel_of_step hab
    obtain ⟨e⟩ := ProjectionIso.nonempty_of_rectMvN
      (Cycle.RectMvN.of_rel hrel)
    exact hiso e

/-- The conditional additive characteristic on the actual projection-cycle
K₀ group, with the invariance hypothesis kept explicit. -/
def canonicalKZeroHomOfIsoInvariant (z : Equator)
    (hiso : CanonicalIndexIsoInvariant (X := X) z) :
    KZeroSpace (X × SphereTwo) →+ KZeroSpace X :=
  (canonicalCycleAdditiveCharacteristic z hiso).toKZeroHom

/-- On a concrete positive projection class, the conditional K₀ map
computes exactly the already defined canonical finite-family index. -/
theorem canonicalKZeroHomOfIsoInvariant_projection
    (z : Equator) (hiso : CanonicalIndexIsoInvariant (X := X) z)
    {n : ℕ} (P : ProjectionFamily (X × SphereTwo) (Fin n)) :
    canonicalKZeroHomOfIsoInvariant z hiso P.toKZero =
      canonicalParametricTransitionIndex P z := by
  change (canonicalCycleAdditiveCharacteristic z hiso).toKZeroHom
    (KZero.mk P.toCycle) = _
  rw [CycleAdditiveCharacteristic.toKZeroHom_mk]
  change canonicalCycleTransitionIndex z P.toCycle = _
  change canonicalParametricTransitionIndex
    (ProjectionFamily.ofMatrixSection P.toMatrixSection
      P.isStarProjection_toMatrixSection) z = _
  rw [ProjectionFamily.ofMatrixSection_toMatrixSection]

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.HemisphereStable
