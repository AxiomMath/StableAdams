module

import all TauCeti.Topology.Algebra.UnitaryGroup
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.Topology.Homotopy.Contractible
public import Mathlib.Topology.Instances.Matrix
import Mathlib.Tactic.Measurability.Init
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.KTheory.ProjectionFamily.Isomorphism.UnitColumnComplement
import StableAdams.Topology.Algebra.SpecialUnitaryGroup.ColumnComplementExtension
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Continuous unitary lift of a unit-column family over a contractible base

The unstabilized complement frame and rank-one column transfer give an
actual continuous family of full unitary matrices carrying the column at
one chosen point to the varying column.
-/

noncomputable section

namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory.SUColumnAssembly

open Matrix StableAdams.SphereKTheory.ComplexTopologicalKTheory
open scoped Matrix ComplexOrder

variable {X : Type*} [TopologicalSpace X] [CompactSpace X]
  [ContractibleSpace X]

/-- A continuous unitary transport for a continuous family of unit columns,
with the fixed starting column chosen at any point of a compact contractible base. -/
theorem exists_unitaryTransport (n : ℕ)
    (f : C(X, Fin (1+n) → ℂ))
    (hf : ∀ x, star (f x) ⬝ᵥ (f x) = 1)
    (x₀ : X) :
    ∃ U : C(X, Matrix.unitaryGroup (Fin (1+n)) ℂ),
      ∀ x, (U x).1 *ᵥ (f x₀) = f x := by
  obtain ⟨W, hWcont, hW₀, hW₁⟩ :=
    unitColumnComplement_exists_frame n f hf x₀
  let T : X → Matrix (Fin (1+n)) (Fin (1+n)) ℂ :=
    fun x => columnTransfer (f x) (f x₀) + W x
  have hL : Continuous (fun x : X => columnTransfer (f x) (f x₀)) := by
    simpa [columnTransfer] using
      (f.continuous.matrix_vecMulVec
        (continuous_const : Continuous (fun _ : X => star (f x₀))))
  have hT : Continuous T := hL.add hWcont
  have hmem (x : X) : T x ∈ Matrix.unitaryGroup (Fin (1+n)) ℂ := by
    apply columnTransfer_add_complement_unitary (f x) (f x₀) (hf x) (W x)
    · simpa [line] using hW₀ x
    · simpa [line] using hW₁ x
  refine ⟨⟨fun x => ⟨T x, hmem x⟩, Continuous.subtype_mk hT _⟩, ?_⟩
  intro x
  change T x *ᵥ (f x₀) = f x
  exact columnTransfer_add_complement_mulVec (f x) (f x₀)
    (hf x₀) (W x) (by simpa [line] using hW₀ x)

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory.SUColumnAssembly
