module

public import StableAdams.Topology.Homotopy.Cofibration.ConeQuotient.ConeToQuotient

import all TauCeti.Topology.Homotopy.Extension.Basic
import Mathlib.Tactic.Measurability.Init
import StableAdams.Tactic.Extensions

@[expose] public section

set_option backward.privateInPublic true

/-!
The HEP-based cone-to-quotient and quotient-to-cone maps compose to a map
homotopic to the identity on the one-point quotient. The homotopy descends
because its restriction to the collapsed closed subset remains at infinity.
-/

noncomputable section
namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory.ConeSmashHEP

open StableAdams.SphereKTheory.TopologicalMappingCone
open StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottSmashGeometry

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]

private theorem extendedAttaching_quotient_of_mem
    (A : Set X) (hA : IsClosed A)
    (hHEP : TauCeti.HasHomotopyExtensionProperty A)
    (s : unitInterval) (x : X) (hx : x ∈ A) :
    coneToQuotient A hA (extendedAttaching A hA hHEP (s, x)) =
      (OnePoint.infty : OnePoint (OpenComplement A)) := by
  have h := extendedAttaching_mem A hA hHEP s (⟨x, hx⟩ : A)
  change extendedAttaching A hA hHEP (s, x) =
    cylinder (inclusion A) (⟨x, hx⟩, s) at h
  rw [h, coneToQuotient_cylinder]

private theorem quotientDeform_factorsThrough
    (A : Set X) (hA : IsClosed A)
    (hHEP : TauCeti.HasHomotopyExtensionProperty A)
    (s : unitInterval) :
    Function.FactorsThrough
      (fun x : X => coneToQuotient A hA
        (extendedAttaching A hA hHEP (s, x)))
      (quotientCollapse A hA) := by
  intro x y hxy
  rcases (openComplementCollapse_eq_iff x y).mp hxy with ⟨hx, hy⟩ | rfl
  · have hxa : x ∈ A := by simpa [OpenComplement] using hx
    have hya : y ∈ A := by simpa [OpenComplement] using hy
    change coneToQuotient A hA (extendedAttaching A hA hHEP (s, x)) =
      coneToQuotient A hA (extendedAttaching A hA hHEP (s, y))
    calc
      _ = OnePoint.infty := extendedAttaching_quotient_of_mem A hA hHEP s x hxa
      _ = _ := (extendedAttaching_quotient_of_mem A hA hHEP s y hya).symm
  · rfl

/-- Descent of the HEP extension homotopy to the one-point quotient. -/
def quotientDeform (A : Set X) (hA : IsClosed A) (hne : A.Nonempty)
    (hHEP : TauCeti.HasHomotopyExtensionProperty A) :
    C(unitInterval × OnePoint (OpenComplement A),
      OnePoint (OpenComplement A)) := by
  let hq := quotientCollapse_isQuotientMap A hA hne
  let F : C(unitInterval × X, OnePoint (OpenComplement A)) :=
    (coneToQuotient A hA).comp (extendedAttaching A hA hHEP)
  let V : unitInterval × OnePoint (OpenComplement A) →
      OnePoint (OpenComplement A) := fun p =>
    (hq.lift
      ⟨fun x => F (p.1, x), F.continuous.comp
        (continuous_const.prodMk continuous_id)⟩
      (quotientDeform_factorsThrough A hA hHEP p.1)) p.2
  have hV : Continuous V := by
    apply hq.continuous_lift_prod_right
    have hVF : (fun p : unitInterval × X =>
        V (p.1, quotientCollapse A hA p.2)) = F := by
      funext p
      have h := congrArg
        (fun v : C(X, OnePoint (OpenComplement A)) => v p.2)
        (hq.lift_comp
          ⟨fun x => F (p.1, x), F.continuous.comp
            (continuous_const.prodMk continuous_id)⟩
          (quotientDeform_factorsThrough A hA hHEP p.1))
      exact h
    rw [hVF]
    exact F.continuous
  exact ⟨V, hV⟩

@[simp] theorem quotientDeform_collapse (A : Set X) (hA : IsClosed A)
    (hne : A.Nonempty) (hHEP : TauCeti.HasHomotopyExtensionProperty A)
    (s : unitInterval) (x : X) :
    quotientDeform A hA hne hHEP (s, quotientCollapse A hA x) =
      coneToQuotient A hA (extendedAttaching A hA hHEP (s, x)) := by
  have h := congrArg
    (fun v : C(X, OnePoint (OpenComplement A)) => v x)
    ((quotientCollapse_isQuotientMap A hA hne).lift_comp
      ⟨fun x => coneToQuotient A hA (extendedAttaching A hA hHEP (s, x)),
        (coneToQuotient A hA).continuous.comp
          ((extendedAttaching A hA hHEP).continuous.comp
            (continuous_const.prodMk continuous_id))⟩
      (quotientDeform_factorsThrough A hA hHEP s))
  exact h

private theorem quotientCollapse_surjective (A : Set X) (hA : IsClosed A)
    (hne : A.Nonempty) : Function.Surjective (quotientCollapse A hA) := by
  apply surjective_openComplementCollapse
  obtain ⟨x, hx⟩ := hne
  exact ⟨x, by simpa [OpenComplement] using hx⟩

/-- The quotient deformation starts at the identity. -/
theorem quotientDeform_zero (A : Set X) (hA : IsClosed A)
    (hne : A.Nonempty) (hHEP : TauCeti.HasHomotopyExtensionProperty A)
    (z : OnePoint (OpenComplement A)) :
    quotientDeform A hA hne hHEP (0, z) = z := by
  obtain ⟨x, rfl⟩ := quotientCollapse_surjective A hA hne z
  rw [quotientDeform_collapse, extendedAttaching_zero,
    coneToQuotient_base]

/-- The quotient deformation ends at the composite via the inclusion cone. -/
theorem quotientDeform_one (A : Set X) (hA : IsClosed A)
    (hne : A.Nonempty) (hHEP : TauCeti.HasHomotopyExtensionProperty A)
    (z : OnePoint (OpenComplement A)) :
    quotientDeform A hA hne hHEP (1, z) =
      coneToQuotient A hA (quotientToCone A hA hne hHEP z) := by
  obtain ⟨x, rfl⟩ := quotientCollapse_surjective A hA hne z
  rw [quotientDeform_collapse, quotientToCone_collapse]
  rfl

/-- The canonical cone and quotient maps compose to the identity on the
quotient up to a genuine continuous homotopy. -/
def quotientHomotopy (A : Set X) (hA : IsClosed A)
    (hne : A.Nonempty) (hHEP : TauCeti.HasHomotopyExtensionProperty A) :
    ContinuousMap.Homotopy (ContinuousMap.id (OnePoint (OpenComplement A)))
      ((coneToQuotient A hA).comp (quotientToCone A hA hne hHEP)) where
  toContinuousMap := quotientDeform A hA hne hHEP
  map_zero_left := quotientDeform_zero A hA hne hHEP
  map_one_left := quotientDeform_one A hA hne hHEP

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory.ConeSmashHEP
