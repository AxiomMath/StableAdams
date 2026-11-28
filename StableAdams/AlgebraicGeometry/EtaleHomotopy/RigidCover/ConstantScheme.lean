module

public import StableAdams.AlgebraicGeometry.EtaleHomotopy.CechComparison.Basic
public import StableAdams.AlgebraicGeometry.EtaleHomotopy.Completion.ModelRetract

@[expose] public section

/-!
# The constant simplicial scheme

For a scheme `X`, `cS X` is the constant simplicial scheme on `X`.
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Simplicial

namespace StableAdams.EtaleHomotopyType

variable (Ω : Type u) [Field Ω] (X : Scheme.{u})

/-- The constant simplicial scheme. -/
abbrev cS : SimplicialObject Scheme.{u} := (SimplicialObject.const Scheme.{u}).obj X

variable {Ω X}

variable (C : SSet.{u} ⥤ SSet.{u})

end StableAdams.EtaleHomotopyType
