/-
Copyright (c) 2026 AxiomMath. All rights reserved.
-/
module

public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import StableAdams.AlgebraicGeometry.EtaleCohomology.InverseImage.Basic
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Inverse images in a commutative square

Consider a commutative square of schemes
```
X' --g'--> X
|f'        |f
Y' --g---> Y
```
with `f' ≫ g = g' ≫ f`. Each way around the square gives a composite of the adjunctions
`etInvImageAdj` between inverse and direct images of étale sheaves of abelian groups:

* `sqAdjL g f'`: `etInvImage g ⋙ etInvImage f'` is left adjoint to
  `directImage f' _ ⋙ directImage g _`;
* `sqAdjR f g'`: `etInvImage f ⋙ etInvImage g'` is left adjoint to
  `directImage g' _ ⋙ directImage f _`.
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry GrothendieckTopology

namespace StableAdams.EtaleHomotopyType

namespace Constructible

variable {X Y X' Y' : Scheme.{u}} {f : X ⟶ Y} {g : Y' ⟶ Y} {f' : X' ⟶ Y'} {g' : X' ⟶ X}
  (σ : etPull g ⋙ etPull f' ≅ etPull f ⋙ etPull g')

/-- The composite adjunction `g^* ⋙ f'^* ⊣ f'_* ⋙ g_*`. -/
abbrev sqAdjL (g : Y' ⟶ Y) (f' : X' ⟶ Y') : etInvImage g ⋙ etInvImage f' ⊣
    directImage f' AddCommGrpCat.{u} ⋙ directImage g AddCommGrpCat.{u} :=
  (etInvImageAdj g).comp (etInvImageAdj f')

/-- The composite adjunction `f^* ⋙ g'^* ⊣ g'_* ⋙ f_*`. -/
abbrev sqAdjR (f : X ⟶ Y) (g' : X' ⟶ X) : etInvImage f ⋙ etInvImage g' ⊣
    directImage g' AddCommGrpCat.{u} ⋙ directImage f AddCommGrpCat.{u} :=
  (etInvImageAdj f).comp (etInvImageAdj g')

end Constructible

end StableAdams.EtaleHomotopyType
