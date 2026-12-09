module

public import StableAdams.AlgebraicTopology.KTheory.ProjectionFamily.TimeSlice

import all TauCeti.Topology.Homotopy.Extension.Basic
public import StableAdams.Topology.Homotopy.MappingCone.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Tactic.Measurability.Init
import StableAdams.Topology.Homotopy.MappingCone.BaseEmbedding
import StableAdams.Topology.Homotopy.MappingCone.BaseCofibration
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Extending a finite projection homotopy from the base of a mapping cone

The base is a closed cofibration. A homotopy through actual finite complex
star projections on the embedded base therefore extends to a homotopy of
projection families over the whole cone, with an exact initial family.
-/

noncomputable section

namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.Cofiber

open StableAdams.SphereKTheory.ComplexTopologicalKTheory
open StableAdams.SphereKTheory.TopologicalMappingCone

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- The topological space of finite complex star projections. -/
abbrev FiniteProjection (n : ℕ) :=
  {q : Matrix (Fin n) (Fin n) ℂ // IsStarProjection q}

/-- A finite projection family as a continuous map into the projection space. -/
def finiteProjectionMap {Z : Type} [TopologicalSpace Z]
    {n : ℕ} (P : ProjectionFamily Z (Fin n)) : C(Z, FiniteProjection n) :=
  ⟨fun z => ⟨P z, P.isStarProjection z⟩,
    P.continuous.subtype_mk _⟩

/-- The homotopy extension property of the cone base applies with the actual
projection space as target. -/
theorem exists_projectionHomotopy_extension {n : ℕ}
    (f : C(X, Y)) (P : ProjectionFamily (Space f) (Fin n))
    (H : ProjectionFamily (Y × unitInterval) (Fin n))
    (hzero : H.timeSlice 0 = ProjectionFamily.pullback (base f) P) :
    ∃ G : ProjectionFamily (Space f × unitInterval) (Fin n),
      G.timeSlice 0 = P ∧
      ∀ t : unitInterval,
        ProjectionFamily.pullback (base f) (G.timeSlice t) = H.timeSlice t := by
  let g : C(Space f, FiniteProjection n) := finiteProjectionMap P
  let h : C(unitInterval × Set.range (base f), FiniteProjection n) :=
    ⟨fun p => ⟨H ((baseHomeomorphImage f).symm p.2, p.1),
      H.isStarProjection _⟩, by
        have hc : Continuous (fun p : unitInterval × Set.range (base f) =>
            ((baseHomeomorphImage f).symm p.2, p.1)) :=
          (((baseHomeomorphImage f).symm.continuous.comp continuous_snd).prodMk
            continuous_fst)
        exact (H.continuous.comp hc).subtype_mk _⟩
  have hstart : ∀ a : Set.range (base f), h (0, a) = g a := by
    rintro ⟨z, ⟨y, rfl⟩⟩
    apply Subtype.ext
    have hrep : (baseHomeomorphImage f).symm
        ⟨base f y, ⟨y, rfl⟩⟩ = y :=
      (baseHomeomorphImage f).symm_apply_apply y
    have hy := congrArg (fun Q : ProjectionFamily Y (Fin n) => Q y) hzero
    change H (y, 0) = P (base f y) at hy
    change H ((baseHomeomorphImage f).symm
      ⟨base f y, ⟨y, rfl⟩⟩, 0) = P (base f y)
    rw [hrep]
    exact hy
  obtain ⟨F, hFzero, hFbase⟩ :=
    TauCeti.HasHomotopyExtensionProperty.exists_extension_of_isClosed
      (isClosed_range_base f) (base_hasHomotopyExtensionProperty f) g h hstart
  let G : ProjectionFamily (Space f × unitInterval) (Fin n) :=
    ⟨fun p => (F (p.2, p.1)).1,
      continuous_subtype_val.comp
        (F.continuous.comp (continuous_snd.prodMk continuous_fst)),
      fun p => (F (p.2, p.1)).2⟩
  refine ⟨G, ?_, ?_⟩
  · apply ProjectionFamily.ext
    intro z
    change (F (0, z)).1 = P z
    have hh := congrArg Subtype.val (hFzero z)
    change (F (0, z)).1 = P z at hh
    exact hh
  · intro t
    apply ProjectionFamily.ext
    intro y
    have hrep : (baseHomeomorphImage f).symm
        ⟨base f y, ⟨y, rfl⟩⟩ = y :=
      (baseHomeomorphImage f).symm_apply_apply y
    have hy := hFbase t ⟨base f y, ⟨y, rfl⟩⟩
    have hh := congrArg Subtype.val hy
    change (F (t, base f y)).1 =
      H ((baseHomeomorphImage f).symm ⟨base f y, ⟨y, rfl⟩⟩, t) at hh
    rw [hrep] at hh
    change (F (t, base f y)).1 = H (y, t)
    exact hh

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.Cofiber
