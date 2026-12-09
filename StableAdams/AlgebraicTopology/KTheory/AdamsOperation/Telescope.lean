module

public import StableAdams.AlgebraicTopology.KTheory.AdamsOperation.Additive
public import StableAdams.AlgebraicTopology.KTheory.VectorBundle.TelescopeEquiv
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The classical Adams operations on the telescope model `[X, T]`

`kzeroTelEquivS : KZeroS X ≃ TCls X` identifies the group completion of the actual classes with
homotopy classes of maps into the telescope `T = Tel`, for every compact `X` (no connectivity
hypothesis). Transporting the classical `ψ^q` (`psiK`, defined from the actual exterior powers,
nothing from the Frobenius side) gives **`psiT q : TCls X → TCls X`**.
-/

noncomputable section

open StableAdams.ConnectiveComplexKTheory.KGeom

namespace StableAdams.ArithmeticFractureSquare.ClassicalAdams

variable {X : Type} [TopologicalSpace X] [CompactSpace X]

/-- **The classical `q`-th Adams operation on the telescope classes `[X, T]`.** -/
def psiT (q : ℕ) (t : TCls X) : TCls X := kzeroTelEquivS (psiK q (kzeroTelEquivS.symm t))

variable {Y : Type} [TopologicalSpace Y] [CompactSpace Y]

end StableAdams.ArithmeticFractureSquare.ClassicalAdams
