module

public import StableAdams.AlgebraicTopology.KTheory.BottClass.PointEvaluation
public import Mathlib.Topology.Compactification.OnePoint.Basic
import Mathlib.Tactic.Linter.HaveILetI
import Mathlib.Tactic.Measurability.Init
import Mathlib.Tactic.TypeStar
import StableAdams.Tactic.Extensions

@[expose] public section

set_option backward.privateInPublic true

/-!
# Collapse of the literal Bott fat wedge

A compact Hausdorff space maps to the one-point compactification of an open
subset by sending its complement to infinity.  We apply this to the complement
of the actual Bott fat wedge in `SphereTwo × SphereTwo`.
-/

noncomputable section

namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottSmashGeometry

/-- Send the complement of an open set to infinity, retaining each point of
that open set as a subtype point. -/
def openComplementCollapse {X : Type*} [TopologicalSpace X] (U : Set X) :
    X → OnePoint U := by
  classical
  exact fun x => if hx : x ∈ U then ((⟨x, hx⟩ : U) : OnePoint U) else OnePoint.infty

@[simp] theorem openComplementCollapse_of_mem {X : Type*} [TopologicalSpace X]
    {U : Set X} {x : X} (hx : x ∈ U) :
    openComplementCollapse U x = ((⟨x, hx⟩ : U) : OnePoint U) := by
  simp [openComplementCollapse, hx]

@[simp] theorem openComplementCollapse_of_notMem {X : Type*} [TopologicalSpace X]
    {U : Set X} {x : X} (hx : x ∉ U) :
    openComplementCollapse U x = OnePoint.infty := by
  simp [openComplementCollapse, hx]

private theorem mem_subtype_image_iff {X : Type*} {U : Set X}
    (K : Set U) (x : X) :
    x ∈ ((↑) : U → X) '' K ↔ ∃ hx : x ∈ U, (⟨x, hx⟩ : U) ∈ K := by
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact ⟨u.property, by simpa using hu⟩
  · rintro ⟨hx, hK⟩
    exact ⟨⟨x, hx⟩, hK, rfl⟩

/-- Continuity of the collapse map, including at the collapsed complement.
The compact-complement condition in the `OnePoint` topology is used exactly
at infinity. -/
theorem continuous_openComplementCollapse {X : Type*} [TopologicalSpace X]
    [CompactSpace X] [T2Space X] {U : Set X} (hU : IsOpen U) :
    Continuous (openComplementCollapse U) := by
  apply continuous_def.mpr
  intro s hs
  by_cases hInf : (OnePoint.infty : OnePoint U) ∈ s
  · let K : Set U := (((↑) : U → OnePoint U) ⁻¹' s)ᶜ
    have hK : IsCompact K := by
      exact ((OnePoint.isOpen_iff_of_mem hInf).mp hs).2
    have hpre : openComplementCollapse U ⁻¹' s = (((↑) : U → X) '' K)ᶜ := by
      ext x
      simp only [Set.mem_preimage, Set.mem_compl_iff]
      rw [mem_subtype_image_iff K x]
      by_cases hx : x ∈ U
      · simp [openComplementCollapse, hx, K]
      · simp [openComplementCollapse, hx, hInf]
    rw [hpre]
    exact (hK.image continuous_subtype_val).isClosed.isOpen_compl
  · let V : Set U := ((↑) : U → OnePoint U) ⁻¹' s
    have hV : IsOpen V := (OnePoint.isOpen_iff_of_notMem hInf).mp hs
    have hpre : openComplementCollapse U ⁻¹' s = ((↑) : U → X) '' V := by
      ext x
      simp only [Set.mem_preimage]
      rw [mem_subtype_image_iff V x]
      by_cases hx : x ∈ U
      · simp [openComplementCollapse, hx, V]
      · simp [openComplementCollapse, hx, hInf]
    rw [hpre]
    exact hU.isOpenMap_subtype_val V hV

/-- Every point of the one-point compactification is hit when the collapsed
complement contains a point. -/
theorem surjective_openComplementCollapse {X : Type*} [TopologicalSpace X]
    {U : Set X} (hproper : ∃ x : X, x ∉ U) :
    Function.Surjective (openComplementCollapse U) := by
  intro z
  induction z using OnePoint.rec with
  | infty =>
      obtain ⟨x, hx⟩ := hproper
      exact ⟨x, openComplementCollapse_of_notMem hx⟩
  | coe u =>
      exact ⟨u.1, openComplementCollapse_of_mem u.2⟩

/-- The only nontrivial fiber is the entire collapsed complement. -/
theorem openComplementCollapse_eq_iff {X : Type*} [TopologicalSpace X]
    {U : Set X} (x y : X) :
    openComplementCollapse U x = openComplementCollapse U y ↔
      (x ∉ U ∧ y ∉ U) ∨ x = y := by
  by_cases hx : x ∈ U
  · by_cases hy : y ∈ U
    · simp [openComplementCollapse, hx, hy, Subtype.mk.injEq]
    · have hxy : x ≠ y := by
        intro h
        exact hy (h ▸ hx)
      simp [openComplementCollapse, hx, hy, hxy]
  · by_cases hy : y ∈ U
    · have hxy : x ≠ y := by
        intro h
        exact hx (h.symm ▸ hy)
      simp [openComplementCollapse, hx, hy, hxy]
    · simp [openComplementCollapse, hx, hy]

/-- The collapse is a genuine quotient map from a compact Hausdorff source. -/
theorem isQuotientMap_openComplementCollapse {X : Type*} [TopologicalSpace X]
    [CompactSpace X] [T2Space X] {U : Set X} (hU : IsOpen U)
    (hproper : ∃ x : X, x ∉ U) :
    Topology.IsQuotientMap (openComplementCollapse U) := by
  letI : LocallyCompactSpace U := hU.locallyCompactSpace
  exact Topology.IsQuotientMap.of_surjective_continuous
    (surjective_openComplementCollapse hproper)
    (continuous_openComplementCollapse hU)

open StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory

/-- The open complement of the actual fat wedge at the Bott north pole. -/
abbrev bottWedgeComplement : Set (SphereTwo × SphereTwo) :=
  {p | p.1 ≠ bottNorth ∧ p.2 ≠ bottNorth}

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottSmashGeometry
