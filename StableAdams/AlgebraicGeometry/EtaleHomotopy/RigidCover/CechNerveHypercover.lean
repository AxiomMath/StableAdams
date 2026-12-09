module

public import StableAdams.AlgebraicGeometry.EtaleHomotopy.RigidCech.Basic
public import Mathlib.AlgebraicGeometry.Sites.Etale
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Rigid Čech covers are étale hypercoverings

Let `Ω` be a field receiving every residue field of a scheme `X`. The total space
`∐ₓ Uₓ ⟶ X` of a rigid separated cover is an étale covering, so its augmented Čech nerve
`n ↦ (∐ₓ Uₓ)^{×_X (n+1)}` is a hypercovering of `X` for the big étale pretopology. Degreewise,
the Čech nerves whose diagonal `π₀` is the rigid Čech type `X_ret` are étale hypercoverings.

This gives the inclusion of rigid Čech objects into étale hypercoverings; it does not prove
that this inclusion is cofinal, nor any comparison of pro-homotopy types.
-/

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Simplicial
open StableAdams.AlgebraicPermutativeCategories

namespace StableAdams.EtaleHomotopyType

variable {Ω : Type u} [Field Ω]

/-- The total space of a rigid cover is a single étale covering of the base. -/
theorem RigidCover.singleton_totalMap_mem_etalePretopology {X : Scheme.{u}}
    (hΩ : ∀ z : X, Nonempty (X.residueField z ⟶ CommRingCat.of Ω)) (A : RigidCover Ω X) :
    Presieve.singleton A.totalMap ∈ Scheme.etalePretopology X := by
  refine (Scheme.singleton_mem_precoverage_iff (P := @Etale) A.totalMap).2 ⟨fun z => ?_, ?_⟩
  · obtain ⟨x, y, hy⟩ := A.jointly_surjective hΩ z
    exact ⟨Sigma.ι (fun x => (A.nbhd x).U) x y, by
      rw [← Scheme.Hom.comp_apply, RigidCover.ι_totalMap, hy]⟩
  · have := HasRingHomProperty.instIsZariskiLocalAtSource (P := @Etale)
    exact IsZariskiLocalAtSource.sigmaDesc (P := @Etale) fun x => inferInstance

end StableAdams.EtaleHomotopyType
