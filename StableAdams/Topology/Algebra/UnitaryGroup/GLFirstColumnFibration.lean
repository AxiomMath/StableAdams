module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Matrix.Mul
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The general linear group `GL_k(ℂ)` and the standard basis vectors

`GLm k = (Matrix (Fin k) (Fin k) ℂ)ˣ` is `GL_k(ℂ)` as the units of the matrix algebra, and `ev i`
is the basis vector `eᵢ` of `Fin (n + 1) → ℂ`.
-/

noncomputable section

open Matrix Set Topology

namespace StableAdams.ConnectiveComplexKTheory.SphereZigzagCoordinates

/-- `GL_k(ℂ)` as the units of the matrix algebra. -/
abbrev GLm (k : ℕ) : Type := (Matrix (Fin k) (Fin k) ℂ)ˣ

variable {n : ℕ}

/-- The basis vector `eᵢ`. -/
abbrev ev (i : Fin (n + 1)) : Fin (n + 1) → ℂ := Pi.single i 1

end StableAdams.ConnectiveComplexKTheory.SphereZigzagCoordinates
