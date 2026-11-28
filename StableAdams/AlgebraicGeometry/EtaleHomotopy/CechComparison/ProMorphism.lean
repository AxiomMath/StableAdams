module

public import StableAdams.CategoryTheory.Pro.Basic
public import StableAdams.AlgebraicGeometry.EtaleHomotopy.RigidHypercover.WithBase
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The rigid hypercover type and the rigid Čech type as pro-objects

For a scheme `X`:

* `hypPro Ω X = (HRRₚ(X), R ↦ π₀ W_R)` and `cechPro Ω X = (RC(X), A ↦ π₀ Č(∐ₓ Aₓ → X))` are
  pro-objects of simplicial sets;
* `midPro Ω X` is the restriction of `cechPro Ω X` along the degree-`0` cover functor
  `cover₀ : HRRₚ(X) ⥤ RC(X)`, which is initial for `X` locally noetherian (`cover₀P_initial`).
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry

namespace StableAdams.EtaleHomotopyType

variable (Ω : Type u) [Field Ω] (X : Scheme.{u})

/-- The rigid hypercover type as a pro-object of simplicial sets. -/
abbrev hypPro : Pro.Obj.{u + 1, u} SSet.{u} :=
  ⟨PointedRigidHypercover Ω X, PointedRigidHypercover.hyperType Ω X⟩

/-- The rigid Čech type as a pro-object of simplicial sets. -/
abbrev cechPro : Pro.Obj.{u + 1, u} SSet.{u} :=
  ⟨StableAdams.AlgebraicPermutativeCategories.RigidCover Ω X, RigidCover.cechType Ω X⟩

/-- The Čech type restricted to `HRRₚ(X)` along the degree-`0` cover functor. -/
abbrev midPro : Pro.Obj.{u + 1, u} SSet.{u} :=
  Pro.restrictObj (cechPro Ω X) (RigidWithBase.cover₀P Ω X)

variable [IsLocallyNoetherian X]

instance cover₀P_initial : (RigidWithBase.cover₀P Ω X).Initial := RigidWithBase.cover₀_initial

end StableAdams.EtaleHomotopyType
