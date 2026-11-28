/-
Copyright (c) 2026 AxiomMath. All rights reserved.
-/
module

public import StableAdams.AlgebraicTopology.GammaSpace.RigidSection.GLProjection
public import StableAdams.AlgebraicTopology.GammaSpace.RigidSection.ZeroSectionNaturality
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The map `ζ` from the zero section of `BGL^top(ℂ, 𝕊)` to `BGL^top(ℂ)`

* `rigSNat`, `rigSGL`: the rigid sections `mayRigS` of `BGL^top(ℂ)` and of `BGL^top(ℂ, 𝕊)`;
* `zeta`: `ζ = zeroNat rigSProj ≫ ι`, the map of zero sections induced by `π_G(𝕊)` followed by the
  zero-section inclusion of `BGL^top(ℂ)`;
* `zeta_eq`: `ζ = ι_GL ≫ π_G(𝕊)`, the restriction of `π_G(𝕊)` to the zero section.
-/

noncomputable section

open CategoryTheory StableAdams.GammaSpaceHomotopyTheory StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.RigidSubset StableAdams.ConnectiveComplexKTheory StableAdams.ConnectiveComplexKTheory.Graded
  StableAdams.ConnectiveComplexKTheory.KGeom StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections

namespace StableAdams.EtaleHomotopyType.GLGamma

/-- The rigid sections of `BGL^top(ℂ)`. -/
abbrev rigSNat : RigS BGLnatGraded := mayRigS glNatTPC_constantSymmetry pointedLabels_glNat

/-- The rigid sections of `BGL^top(ℂ, 𝕊)`. -/
abbrev rigSGL : RigS (mayGraded glTPC) := mayRigS glTPC_constantSymmetry pointedLabels_GL

/-- `ζ : 𝓑(GL^top(ℂ, 𝕊)) → BGL^top(ℂ)`: the induced map of zero sections followed by the zero-section inclusion. -/
abbrev zeta : rigSGL.zeroGamma ⟶ BGLnat :=
  RigSHom.zeroNat (show RigSHom rigSGL rigSNat from rigSProj) ≫ rigSNat.zeroIncl

/-- `ζ` is `π_G(𝕊)` restricted to the zero section. -/
theorem zeta_eq : zeta = rigSGL.zeroIncl ≫ projΓ := rfl

end StableAdams.EtaleHomotopyType.GLGamma
