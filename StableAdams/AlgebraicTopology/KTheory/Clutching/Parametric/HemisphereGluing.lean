module

public import StableAdams.AlgebraicTopology.KTheory.Clutching.Parametric.TransitionLoop
import Mathlib.MeasureTheory.Covering.Besicovitch
import StableAdams.AlgebraicTopology.KTheory.ProjectionFamily.Isomorphism.KZeroEq
import StableAdams.Tactic.Extensions

@[expose] public section

set_option backward.privateInPublic true

/-!
# Gluing actual projection isomorphisms on parameterized hemispheres

Two rectangular partial isometries on the closed hemispheres of the literal
two-sphere give a global projection isomorphism when their matrix values
agree on the common parameterized equator. The gluing uses closed subsets
of `X × SphereTwo` and works for arbitrary topological parameter spaces.
-/

noncomputable section
namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.HemisphereStable

open StableAdams.SphereKTheory.HopfExactHemispherePairs
open StableAdams.SphereKTheory.HopfProductDiskProjectionHemisphere
open StableAdams.SphereKTheory.HopfExactCharacteristicPair
open StableAdams.SphereKTheory.HopfSuspensionHemisphere
open StableAdams.SphereKTheory.JoinProductDiskBoundary
open StableAdams.SphereKTheory.ComplexTopologicalKTheory.Cofiber

private def parametricSphereTime : C(SphereTwo, ℝ) :=
  ⟨fun y => ((suspensionTime
      ((targetHomeomorph 2 (by norm_num)).symm y) : unitInterval) : ℝ),
    continuous_subtype_val.comp
      (continuous_suspensionTime.comp
        (targetHomeomorph 2 (by norm_num)).symm.continuous)⟩

private theorem parametric_isClosed_upper :
    IsClosed (upperTargetHemisphere 2 (by norm_num)) := by
  change IsClosed {y : SphereTwo | (1 / 2 : ℝ) ≤ parametricSphereTime y}
  exact isClosed_le continuous_const parametricSphereTime.continuous

private theorem parametric_isClosed_lower :
    IsClosed (lowerTargetHemisphere 2 (by norm_num)) := by
  change IsClosed {y : SphereTwo | parametricSphereTime y ≤ (1 / 2 : ℝ)}
  exact isClosed_le parametricSphereTime.continuous continuous_const

private theorem parametric_hemispheres_cover :
    upperTargetHemisphere 2 (by norm_num) ∪
      lowerTargetHemisphere 2 (by norm_num) = Set.univ := by
  apply Set.eq_univ_iff_forall.mpr
  intro y
  rcases le_total (1 / 2 : ℝ) (parametricSphereTime y) with h | h
  · exact Or.inl h
  · exact Or.inr h

private theorem parametric_lower_of_not_upper (y : SphereTwo)
    (h : y ∉ upperTargetHemisphere 2 (by norm_num)) :
    y ∈ lowerTargetHemisphere 2 (by norm_num) := by
  change ¬ ((1 / 2 : ℝ) ≤ parametricSphereTime y) at h
  change parametricSphereTime y ≤ (1 / 2 : ℝ)
  exact le_of_lt (lt_of_not_ge h)

private theorem parametric_overlap_equator (y : SphereTwo)
    (hu : y ∈ upperTargetHemisphere 2 (by norm_num))
    (hl : y ∈ lowerTargetHemisphere 2 (by norm_num)) :
    y ∈ targetEquator 2 (by norm_num) := by
  change suspensionTime ((targetHomeomorph 2 (by norm_num)).symm y) = halfTime
  apply Subtype.ext
  change parametricSphereTime y = (1 / 2 : ℝ)
  exact le_antisymm hl hu

variable {X : Type} [TopologicalSpace X]

private def parametricUpperSet : Set (X × SphereTwo) :=
  {p | p.2 ∈ upperTargetHemisphere 2 (by norm_num)}

private def parametricLowerSet : Set (X × SphereTwo) :=
  {p | p.2 ∈ lowerTargetHemisphere 2 (by norm_num)}

private theorem parametric_isClosed_upperSet :
    IsClosed (parametricUpperSet (X := X)) :=
  parametric_isClosed_upper.preimage continuous_snd

private theorem parametric_isClosed_lowerSet :
    IsClosed (parametricLowerSet (X := X)) :=
  parametric_isClosed_lower.preimage continuous_snd

omit [TopologicalSpace X] in
private theorem parametric_sets_cover :
    parametricUpperSet (X := X) ∪ parametricLowerSet (X := X) = Set.univ := by
  apply Set.eq_univ_iff_forall.mpr
  intro p
  rcases (Set.eq_univ_iff_forall.mp parametric_hemispheres_cover p.2) with h | h
  · exact Or.inl h
  · exact Or.inr h

/-- Two genuine rectangular projection isomorphisms over parameterized
closed hemispheres glue when their equator matrices agree pointwise. -/
def ProjectionIso.glueParametricHemispheres {m n : ℕ}
    {P : ProjectionFamily (X × SphereTwo) (Fin m)}
    {Q : ProjectionFamily (X × SphereTwo) (Fin n)}
    (eU : ProjectionIso
      (P.pullback (parametricUpperInclusion X))
      (Q.pullback (parametricUpperInclusion X)))
    (eL : ProjectionIso
      (P.pullback (parametricLowerInclusion X))
      (Q.pullback (parametricLowerInclusion X)))
    (hEq : ∀ p : X × Equator,
      eU.hom (parametricEquatorToUpper X p) =
        eL.hom (parametricEquatorToLower X p)) :
    ProjectionIso P Q := by
  classical
  let H (p : X × SphereTwo) : Matrix (Fin n) (Fin m) ℂ :=
    if hu : p.2 ∈ upperTargetHemisphere 2 (by norm_num) then
      eU.hom (p.1, ⟨p.2, hu⟩)
    else eL.hom (p.1, ⟨p.2, parametric_lower_of_not_upper p.2 hu⟩)
  have hupper (p : X × Upper) : H (p.1, p.2.1) = eU.hom p := by
    simp only [H, dite_eq_left p.2.2]
  have hlower (p : X × Lower) : H (p.1, p.2.1) = eL.hom p := by
    by_cases hu : p.2.1 ∈ upperTargetHemisphere 2 (by norm_num)
    · let z : Equator := ⟨p.2.1,
        parametric_overlap_equator p.2.1 hu p.2.2⟩
      have h := hEq (p.1, z)
      change eU.hom (p.1, ⟨p.2.1, hu⟩) = eL.hom p at h
      simpa only [H, dite_eq_left hu] using h
    · simp only [H, dite_eq_right hu]
  have hHU : ContinuousOn H (parametricUpperSet (X := X)) := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    let toUpper : parametricUpperSet (X := X) → X × Upper :=
      fun p => (p.1.1, ⟨p.1.2, p.2⟩)
    have hto : Continuous toUpper := by
      apply Continuous.prodMk
      · exact continuous_fst.comp continuous_subtype_val
      · apply Continuous.subtype_mk
        exact continuous_snd.comp continuous_subtype_val
    have heq : (fun p : parametricUpperSet (X := X) => H p.1) =
        fun p => eU.hom (toUpper p) := by
      funext p
      exact hupper (toUpper p)
    change Continuous (fun p : parametricUpperSet (X := X) => H p.1)
    rw [heq]
    exact eU.continuous_hom.comp hto
  have hHL : ContinuousOn H (parametricLowerSet (X := X)) := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    let toLower : parametricLowerSet (X := X) → X × Lower :=
      fun p => (p.1.1, ⟨p.1.2, p.2⟩)
    have hto : Continuous toLower := by
      apply Continuous.prodMk
      · exact continuous_fst.comp continuous_subtype_val
      · apply Continuous.subtype_mk
        exact continuous_snd.comp continuous_subtype_val
    have heq : (fun p : parametricLowerSet (X := X) => H p.1) =
        fun p => eL.hom (toLower p) := by
      funext p
      exact hlower (toLower p)
    change Continuous (fun p : parametricLowerSet (X := X) => H p.1)
    rw [heq]
    exact eL.continuous_hom.comp hto
  have hH : Continuous H := by
    have h := hHU.union_of_isClosed hHL
      (parametric_isClosed_upperSet (X := X))
      (parametric_isClosed_lowerSet (X := X))
    rw [parametric_sets_cover] at h
    exact continuousOn_univ.mp h
  refine ⟨H, hH, ?_, ?_⟩
  · intro p
    by_cases hu : p.2 ∈ upperTargetHemisphere 2 (by norm_num)
    · let u : X × Upper := (p.1, ⟨p.2, hu⟩)
      rw [show H p = eU.hom u from hupper u]
      exact (eU.adjoint_mul u).trans (show
        (P.pullback (parametricUpperInclusion X)) u = P p from rfl)
    · let l : X × Lower :=
        (p.1, ⟨p.2, parametric_lower_of_not_upper p.2 hu⟩)
      rw [show H p = eL.hom l from hlower l]
      exact (eL.adjoint_mul l).trans (show
        (P.pullback (parametricLowerInclusion X)) l = P p from rfl)
  · intro p
    by_cases hu : p.2 ∈ upperTargetHemisphere 2 (by norm_num)
    · let u : X × Upper := (p.1, ⟨p.2, hu⟩)
      rw [show H p = eU.hom u from hupper u]
      exact (eU.mul_adjoint u).trans (show
        (Q.pullback (parametricUpperInclusion X)) u = Q p from rfl)
    · let l : X × Lower :=
        (p.1, ⟨p.2, parametric_lower_of_not_upper p.2 hu⟩)
      rw [show H p = eL.hom l from hlower l]
      exact (eL.mul_adjoint l).trans (show
        (Q.pullback (parametricLowerInclusion X)) l = Q p from rfl)

/-- Matching parameterized hemisphere isomorphisms identify the actual
projection-cycle K₀ classes of their global families. -/
theorem ProjectionIso.toKZero_eq_of_glueParametricHemispheres {m n : ℕ}
    {P : ProjectionFamily (X × SphereTwo) (Fin m)}
    {Q : ProjectionFamily (X × SphereTwo) (Fin n)}
    (eU : ProjectionIso
      (P.pullback (parametricUpperInclusion X))
      (Q.pullback (parametricUpperInclusion X)))
    (eL : ProjectionIso
      (P.pullback (parametricLowerInclusion X))
      (Q.pullback (parametricLowerInclusion X)))
    (hEq : ∀ p : X × Equator,
      eU.hom (parametricEquatorToUpper X p) =
        eL.hom (parametricEquatorToLower X p)) :
    P.toKZero = Q.toKZero :=
  (ProjectionIso.glueParametricHemispheres eU eL hEq).toKZero_eq

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.HemisphereStable
