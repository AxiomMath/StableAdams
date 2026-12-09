/-
Copyright (c) 2026 AxiomMath. All rights reserved.
-/
module

public import StableAdams.AlgebraicGeometry.EtaleCohomology.DirectImage.FiniteCohomology
public import StableAdams.AlgebraicGeometry.EtaleCohomology.ClosedImmersion.Complement

@[expose] public section

/-!
# Closed immersions are finite

* `isFinite_of_isClosedImmersion`: a closed immersion of schemes is a finite morphism (an instance).
-/

noncomputable section

universe w' u

open CategoryTheory Limits Opposite AlgebraicGeometry GrothendieckTopology

namespace StableAdams.EtaleHomotopyType

namespace Constructible

/-- A closed immersion is finite. -/
instance (priority := 100) isFinite_of_isClosedImmersion {Z X : Scheme.{u}} (i : Z ⟶ X)
    [IsClosedImmersion i] : IsFinite i :=
  ((IsClosedImmersion.iff_isFinite_and_mono i).1 inferInstance).1

variable {U X Z : Scheme.{u}} (j : U ⟶ X) [IsOpenImmersion j] (i : Z ⟶ X) [IsClosedImmersion i]

variable (hc : Set.range i = (Set.range j)ᶜ)

variable [HasExt.{w'} (Sheaf X.smallEtaleTopology AddCommGrpCat.{u})]
  [HasExt.{w'} (Sheaf Z.smallEtaleTopology AddCommGrpCat.{u})]

end Constructible

end StableAdams.EtaleHomotopyType
