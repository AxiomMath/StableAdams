module

public import StableAdams.Topology.Sphere.Hemisphere.Equator
import Mathlib.Tactic.Measurability.Init
import StableAdams.AlgebraicTopology.KTheory.ProjectionFamily.Isomorphism.KZeroEq
import StableAdams.Tactic.Extensions

@[expose] public section

set_option backward.privateInPublic true

/-!
# Gluing genuine finite projection isomorphisms on the S² hemispheres

Continuous partial isometries on the two closed hemispheres glue when their
actual equator restrictions agree. This produces a global projection
isomorphism, hence equality in projection-cycle K₀.
-/

noncomputable section

namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.HemisphereStable

open StableAdams.SphereKTheory.HopfExactHemispherePairs
open StableAdams.SphereKTheory.HopfProductDiskProjectionHemisphere
open StableAdams.SphereKTheory.HopfExactCharacteristicPair
open StableAdams.SphereKTheory.HopfSuspensionHemisphere
open StableAdams.SphereKTheory.JoinProductDiskBoundary
open StableAdams.SphereKTheory.ComplexTopologicalKTheory.Cofiber

private def sphereTime : C(SphereTwo, ℝ) :=
  ⟨fun y => ((suspensionTime
      ((targetHomeomorph 2 (by norm_num)).symm y) : unitInterval) : ℝ),
    continuous_subtype_val.comp
      (continuous_suspensionTime.comp
        (targetHomeomorph 2 (by norm_num)).symm.continuous)⟩

private theorem isClosed_upper :
    IsClosed (upperTargetHemisphere 2 (by norm_num)) := by
  change IsClosed {y : SphereTwo | (1 / 2 : ℝ) ≤ sphereTime y}
  exact isClosed_le continuous_const sphereTime.continuous

private theorem isClosed_lower :
    IsClosed (lowerTargetHemisphere 2 (by norm_num)) := by
  change IsClosed {y : SphereTwo | sphereTime y ≤ (1 / 2 : ℝ)}
  exact isClosed_le sphereTime.continuous continuous_const

private theorem hemispheres_cover :
    upperTargetHemisphere 2 (by norm_num) ∪
      lowerTargetHemisphere 2 (by norm_num) = Set.univ := by
  apply Set.eq_univ_iff_forall.mpr
  intro y
  rcases le_total (1 / 2 : ℝ) (sphereTime y) with h | h
  · exact Or.inl h
  · exact Or.inr h

private theorem lower_of_not_upper (y : SphereTwo)
    (h : y ∉ upperTargetHemisphere 2 (by norm_num)) :
    y ∈ lowerTargetHemisphere 2 (by norm_num) := by
  change ¬ ((1 / 2 : ℝ) ≤ sphereTime y) at h
  change sphereTime y ≤ (1 / 2 : ℝ)
  exact le_of_lt (lt_of_not_ge h)

private theorem overlap_equator (y : SphereTwo)
    (hu : y ∈ upperTargetHemisphere 2 (by norm_num))
    (hl : y ∈ lowerTargetHemisphere 2 (by norm_num)) :
    y ∈ targetEquator 2 (by norm_num) := by
  change suspensionTime ((targetHomeomorph 2 (by norm_num)).symm y) = halfTime
  apply Subtype.ext
  change sphereTime y = (1 / 2 : ℝ)
  exact le_antisymm hl hu

/-- Two actual finite projection isomorphisms on the closed hemispheres
that agree on the common equator glue to a global sphere isomorphism. -/
def ProjectionIso.glueHemispheres {m n : ℕ}
    {p : ProjectionFamily SphereTwo (Fin m)}
    {q : ProjectionFamily SphereTwo (Fin n)}
    (eU : ProjectionIso (upperRestriction p) (upperRestriction q))
    (eL : ProjectionIso (lowerRestriction p) (lowerRestriction q))
    (hEq : ∀ z : Equator,
      eU.hom (equatorToUpper z) = eL.hom (equatorToLower z)) :
    ProjectionIso p q := by
  classical
  let H (y : SphereTwo) : Matrix (Fin n) (Fin m) ℂ :=
    if hu : y ∈ upperTargetHemisphere 2 (by norm_num) then
      eU.hom ⟨y, hu⟩
    else eL.hom ⟨y, lower_of_not_upper y hu⟩
  have hupper (u : Upper) : H u.1 = eU.hom u := by
    simp only [H, dite_eq_left u.2]
  have hlower (l : Lower) : H l.1 = eL.hom l := by
    by_cases hu : l.1 ∈ upperTargetHemisphere 2 (by norm_num)
    · let z : Equator := ⟨l.1, overlap_equator l.1 hu l.2⟩
      have h := hEq z
      change eU.hom ⟨l.1, hu⟩ = eL.hom l at h
      simpa only [H, dite_eq_left hu] using h
    · simp only [H, dite_eq_right hu]
  have hHU : ContinuousOn H (upperTargetHemisphere 2 (by norm_num)) := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    have h : (fun u : Upper => H u.1) = eU.hom := by
      funext u
      exact hupper u
    change Continuous (fun u : Upper => H u.1)
    rw [h]
    exact eU.continuous_hom
  have hHL : ContinuousOn H (lowerTargetHemisphere 2 (by norm_num)) := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    have h : (fun l : Lower => H l.1) = eL.hom := by
      funext l
      exact hlower l
    change Continuous (fun l : Lower => H l.1)
    rw [h]
    exact eL.continuous_hom
  have hH : Continuous H := by
    have h := hHU.union_of_isClosed hHL isClosed_upper isClosed_lower
    rw [hemispheres_cover] at h
    exact continuousOn_univ.mp h
  refine ⟨H, hH, ?_, ?_⟩
  · intro y
    by_cases hu : y ∈ upperTargetHemisphere 2 (by norm_num)
    · let u : Upper := ⟨y, hu⟩
      rw [show H y = eU.hom u from hupper u]
      exact (eU.adjoint_mul u).trans (show (upperRestriction p) u = p y from rfl)
    · let l : Lower := ⟨y, lower_of_not_upper y hu⟩
      rw [show H y = eL.hom l from hlower l]
      exact (eL.adjoint_mul l).trans (show (lowerRestriction p) l = p y from rfl)
  · intro y
    by_cases hu : y ∈ upperTargetHemisphere 2 (by norm_num)
    · let u : Upper := ⟨y, hu⟩
      rw [show H y = eU.hom u from hupper u]
      exact (eU.mul_adjoint u).trans (show (upperRestriction q) u = q y from rfl)
    · let l : Lower := ⟨y, lower_of_not_upper y hu⟩
      rw [show H y = eL.hom l from hlower l]
      exact (eL.mul_adjoint l).trans (show (lowerRestriction q) l = q y from rfl)

/-- The glued finite projection isomorphism identifies the actual
projection-cycle K₀ classes on the literal two-sphere. -/
theorem ProjectionIso.toKZero_eq_of_glueHemispheres {m n : ℕ}
    {p : ProjectionFamily SphereTwo (Fin m)}
    {q : ProjectionFamily SphereTwo (Fin n)}
    (eU : ProjectionIso (upperRestriction p) (upperRestriction q))
    (eL : ProjectionIso (lowerRestriction p) (lowerRestriction q))
    (hEq : ∀ z : Equator,
      eU.hom (equatorToUpper z) = eL.hom (equatorToLower z)) :
    p.toKZero = q.toKZero :=
  (ProjectionIso.glueHemispheres eU eL hEq).toKZero_eq

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.HemisphereStable
