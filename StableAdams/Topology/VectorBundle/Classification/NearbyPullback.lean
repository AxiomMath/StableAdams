module

public import StableAdams.Topology.VectorBundle.Classification.WhitneySum
public import Mathlib.Analysis.CStarAlgebra.Matrix

@[expose] public section

/-!
# Transverse families of projections

For `P ∈ G(n, K)` the matrix `P` is Hermitian and idempotent (`grass_herm`, `grass_idem`,
`grass_mulVec_idem`). Two maps `f, g : X → G(n, K)` are transverse (`Transverse f g`) when
`range f(x) ∩ ker g(x) = 0` and `range g(x) ∩ ker f(x) = 0` for all `x`.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Matrix Set Function Topology Bundle
open scoped Matrix.Norms.L2Operator ComplexOrder

namespace StableAdams.ConnectiveComplexKTheory.KGeom

variable {X : Type} [TopologicalSpace X] {n K : ℕ}

/-! ### Projection identities -/

theorem grass_herm (P : Grass n K) : P.1ᴴ = P.1 :=
  (Matrix.star_eq_conjTranspose P.1).symm.trans P.2.1.isSelfAdjoint.star_eq

theorem grass_idem (P : Grass n K) : P.1 * P.1 = P.1 := P.2.1.isIdempotentElem.eq

theorem grass_mulVec_idem (P : Grass n K) (v : Fin K → ℂ) : P.1 *ᵥ (P.1 *ᵥ v) = P.1 *ᵥ v := by
  rw [Matrix.mulVec_mulVec, grass_idem]

/-! ### Transverse families -/

variable (f g : C(X, Grass n K))

/-- `range f(x) ∩ ker g(x) = 0` and `range g(x) ∩ ker f(x) = 0`. -/
def Transverse : Prop :=
  (∀ x v, (f x).1 *ᵥ v = v → (g x).1 *ᵥ v = 0 → v = 0) ∧
    ∀ x v, (g x).1 *ᵥ v = v → (f x).1 *ᵥ v = 0 → v = 0

variable (hT : Transverse f g)

variable {E : X → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)]
  [TopologicalSpace (TotalSpace (Fin n → ℂ) E)]

end StableAdams.ConnectiveComplexKTheory.KGeom
