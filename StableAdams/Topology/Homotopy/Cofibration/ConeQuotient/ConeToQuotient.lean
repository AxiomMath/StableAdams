module

public import StableAdams.Topology.Homotopy.Cofibration.ConeQuotient.OpenComplementCollapse

import all TauCeti.Topology.Homotopy.Extension.Basic
public import StableAdams.Topology.Homotopy.MappingCone.Basic
public import TauCeti.Topology.Homotopy.Extension.Basic
import Mathlib.Tactic.Measurability.Init
import StableAdams.Tactic.Extensions

@[expose] public section

set_option backward.privateInPublic true

/-!
For a closed nonempty cofibration A ⊂ X in a compact Hausdorff space,
the mapping cone of the inclusion maps to the one-point quotient of X\A.
The homotopy extension property constructs an inverse on that quotient.
Homotopy inverse laws are proved separately.
-/

noncomputable section
namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory.ConeSmashHEP

open StableAdams.SphereKTheory.TopologicalMappingCone
open StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottSmashGeometry

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]

abbrev OpenComplement (A : Set X) : Set X := Aᶜ

/-- The inclusion of a closed subset. -/
def inclusion (A : Set X) : C(A, X) :=
  ⟨Subtype.val, continuous_subtype_val⟩

/-- Collapse the complement of a closed subset to a one-point
compactification, keeping each complementary point. -/
def quotientCollapse (A : Set X) (hA : IsClosed A) : C(X, OnePoint (OpenComplement A)) :=
  ⟨openComplementCollapse (OpenComplement A),
    continuous_openComplementCollapse hA.isOpen_compl⟩

/-- The ordinary quotient collapse is a quotient map. -/
theorem quotientCollapse_isQuotientMap (A : Set X) (hA : IsClosed A)
    (hne : A.Nonempty) : Topology.IsQuotientMap (quotientCollapse A hA) := by
  change Topology.IsQuotientMap (openComplementCollapse (OpenComplement A))
  apply isQuotientMap_openComplementCollapse hA.isOpen_compl
  obtain ⟨x, hx⟩ := hne
  exact ⟨x, by simpa using hx⟩

/-- Collapsing the inclusion cone's cylinder and apex gives the canonical
continuous cone-to-quotient map. -/
def coneToQuotient (A : Set X) (hA : IsClosed A) :
    C(Space (inclusion A), OnePoint (OpenComplement A)) := by
  let k : C(A × unitInterval, OnePoint (OpenComplement A)) :=
    ⟨fun _ => OnePoint.infty, continuous_const⟩
  refine lift (inclusion A) (quotientCollapse A hA) k OnePoint.infty ?_ ?_
  · intro a
    apply openComplementCollapse_of_notMem
    change ¬¬(a : X) ∈ A
    exact not_not_intro a.2
  · intro a
    rfl

@[simp] theorem coneToQuotient_base (A : Set X) (hA : IsClosed A) (x : X) :
    coneToQuotient A hA (base (inclusion A) x) = quotientCollapse A hA x := rfl

@[simp] theorem coneToQuotient_cylinder (A : Set X) (hA : IsClosed A)
    (a : A) (t : unitInterval) :
    coneToQuotient A hA (cylinder (inclusion A) (a, t)) = OnePoint.infty := rfl

@[simp] theorem coneToQuotient_apex (A : Set X) (hA : IsClosed A) :
    coneToQuotient A hA (apex (inclusion A)) = OnePoint.infty := rfl

/-- The attaching cylinder defines a homotopy on A from the base inclusion
to the cone apex. -/
def attachingHomotopy (A : Set X) :
    C(unitInterval × A, Space (inclusion A)) :=
  ⟨fun p => cylinder (inclusion A) (p.2, p.1),
    (cylinder (inclusion A)).continuous.comp
      (continuous_snd.prodMk continuous_fst)⟩

theorem attachingHomotopy_zero (A : Set X) (a : A) :
    attachingHomotopy A (0, a) = base (inclusion A) a :=
  (base_eq_cylinder_zero (inclusion A) a).symm

/-- Extend the attaching-cylinder homotopy over all of X using the actual
closed homotopy-extension property. -/
def extendedAttaching (A : Set X) (hA : IsClosed A)
    (hHEP : TauCeti.HasHomotopyExtensionProperty A) :
    C(unitInterval × X, Space (inclusion A)) :=
  Classical.choose (hHEP.exists_extension_of_isClosed hA
    (base (inclusion A)) (attachingHomotopy A)
    (attachingHomotopy_zero A))

theorem extendedAttaching_zero (A : Set X) (hA : IsClosed A)
    (hHEP : TauCeti.HasHomotopyExtensionProperty A) (x : X) :
    extendedAttaching A hA hHEP (0, x) = base (inclusion A) x :=
  (Classical.choose_spec (hHEP.exists_extension_of_isClosed hA
    (base (inclusion A)) (attachingHomotopy A)
    (attachingHomotopy_zero A))).1 x

theorem extendedAttaching_mem (A : Set X) (hA : IsClosed A)
    (hHEP : TauCeti.HasHomotopyExtensionProperty A)
    (t : unitInterval) (a : A) :
    extendedAttaching A hA hHEP (t, a) =
      cylinder (inclusion A) (a, t) :=
  (Classical.choose_spec (hHEP.exists_extension_of_isClosed hA
    (base (inclusion A)) (attachingHomotopy A)
    (attachingHomotopy_zero A))).2 t a

/-- The end of the extension is constant on A, hence can descend through
the quotient. -/
def preInverse (A : Set X) (hA : IsClosed A)
    (hHEP : TauCeti.HasHomotopyExtensionProperty A) :
    C(X, Space (inclusion A)) :=
  ⟨fun x => extendedAttaching A hA hHEP (1, x),
    (extendedAttaching A hA hHEP).continuous.comp
      (continuous_const.prodMk continuous_id)⟩

@[simp] theorem preInverse_of_mem (A : Set X) (hA : IsClosed A)
    (hHEP : TauCeti.HasHomotopyExtensionProperty A)
    (a : A) : preInverse A hA hHEP a = apex (inclusion A) := by
  change extendedAttaching A hA hHEP (1, a) = apex (inclusion A)
  erw [extendedAttaching_mem, cylinder_one_eq_apex]

private theorem preInverse_factorsThrough (A : Set X) (hA : IsClosed A)
    (hHEP : TauCeti.HasHomotopyExtensionProperty A) :
    Function.FactorsThrough (preInverse A hA hHEP) (quotientCollapse A hA) := by
  intro x y hxy
  rcases (openComplementCollapse_eq_iff x y).mp hxy with ⟨hx, hy⟩ | rfl
  · have hxa : x ∈ A := by simpa using hx
    have hya : y ∈ A := by simpa using hy
    rw [← show (⟨x, hxa⟩ : A).1 = x from rfl,
      ← show (⟨y, hya⟩ : A).1 = y from rfl]
    rw [preInverse_of_mem A hA hHEP ⟨x, hxa⟩,
      preInverse_of_mem A hA hHEP ⟨y, hya⟩]
  · rfl

/-- An actual continuous map from the one-point quotient back to the
inclusion cone, constructed from HEP rather than a hypothetical retraction. -/
def quotientToCone (A : Set X) (hA : IsClosed A) (hne : A.Nonempty)
    (hHEP : TauCeti.HasHomotopyExtensionProperty A) :
    C(OnePoint (OpenComplement A), Space (inclusion A)) :=
  (quotientCollapse_isQuotientMap A hA hne).lift
    (preInverse A hA hHEP) (preInverse_factorsThrough A hA hHEP)

@[simp] theorem quotientToCone_collapse (A : Set X) (hA : IsClosed A)
    (hne : A.Nonempty) (hHEP : TauCeti.HasHomotopyExtensionProperty A)
    (x : X) :
    quotientToCone A hA hne hHEP (quotientCollapse A hA x) =
      preInverse A hA hHEP x := by
  have h := congrArg
    (fun v : C(X, Space (inclusion A)) => v x)
    ((quotientCollapse_isQuotientMap A hA hne).lift_comp
      (preInverse A hA hHEP) (preInverse_factorsThrough A hA hHEP))
  exact h

@[simp] theorem quotientToCone_infty (A : Set X) (hA : IsClosed A)
    (hne : A.Nonempty) (hHEP : TauCeti.HasHomotopyExtensionProperty A) :
    quotientToCone A hA hne hHEP OnePoint.infty = apex (inclusion A) := by
  let x : X := Classical.choose hne
  have hx : x ∈ A := Classical.choose_spec hne
  have hq : quotientCollapse A hA x = OnePoint.infty :=
    openComplementCollapse_of_notMem (by simpa using hx)
  rw [← hq, quotientToCone_collapse]
  exact preInverse_of_mem A hA hHEP ⟨x, hx⟩

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory.ConeSmashHEP
