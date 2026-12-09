module

public import Mathlib.Topology.Covering.Basic
public import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Tactic.TypeStar
import Mathlib.Topology.LocalAtTarget

@[expose] public section

/-!
# Finite coverings are proper

* **`IsCoveringMap.isClosedMap_of_finite`**: a covering map with finite fibres is closed. Over an
  evenly covered `U ∋ x`, the map is `U × f⁻¹{x} → U`, closed because the fibre is finite (compact).
  Closedness is local on the target (`IsOpenCover.isClosedMap_iff_restrictPreimage`).
* **`IsCoveringMap.isProperMap_of_finite`**: hence it is proper.
-/

open Topology Set

namespace StableAdams.EtaleHomotopyType

namespace Artin

variable {E X : Type*} [TopologicalSpace E] [TopologicalSpace X] {f : E → X}

/-- **Covering maps with finite fibres are closed.** -/
theorem _root_.IsCoveringMap.isClosedMap_of_finite (hf : IsCoveringMap f)
    (hfin : ∀ x, (f ⁻¹' {x}).Finite) : IsClosedMap f := by
  choose _ U hxU hU _ H hH using fun x => hf x
  let u : X → TopologicalSpace.Opens X := fun x => ⟨U x, hU x⟩
  have hu : TopologicalSpace.IsOpenCover u :=
    TopologicalSpace.IsOpenCover.of_sets (v := U) hU
      (Set.eq_univ_of_forall fun x => Set.mem_iUnion.2 ⟨x, hxU x⟩)
  rw [hu.isClosedMap_iff_restrictPreimage]
  intro x
  have : Finite (f ⁻¹' {x}) := (hfin x).to_subtype
  have heq : (u x).1.restrictPreimage f = Prod.fst ∘ H x := by
    funext e
    exact Subtype.ext (hH x e).symm
  rw [heq]
  exact isClosedMap_fst_of_compactSpace.comp (H x).isClosedMap

/-- **Covering maps with finite fibres are proper.** -/
theorem _root_.IsCoveringMap.isProperMap_of_finite (hf : IsCoveringMap f)
    (hfin : ∀ x, (f ⁻¹' {x}).Finite) : IsProperMap f :=
  isProperMap_iff_isClosedMap_and_compact_fibers.2
    ⟨hf.continuous, hf.isClosedMap_of_finite hfin, fun x => (hfin x).isCompact⟩

end Artin

end StableAdams.EtaleHomotopyType
