module

public import StableAdams.AlgebraicTopology.GammaSpace.May.InversePair.RigidSection
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The forgetful comparison of the inverse-pair May object

For a fixed smash datum `P` (in particular `selfEqFixedSmash X`), let `𝓜^±` (`mayRigSObjKE P`) be
the singular-diagonal inverse-pair (enriched) May Γ-space with rigid sections and `𝓜`
(`mayRigSObjK P`) the original forward May object. `wHom P : 𝓜^± ⟶ 𝓜` is the forgetful
comparison `rigHomW P`, as a morphism of `RigSObj`.
-/

open CategoryTheory StableAdams.GammaSpaceHomotopyTheory StableAdams.SectionedFibrationClassification StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.ConnectiveComplexKTheory.MayGamma

noncomputable section

universe u

namespace StableAdams.SectionedFibrationClassification.CBar

variable (P : FixedSmashData.{u})

/-- The actual forgetful comparison `w : 𝓜^± → 𝓜` as a morphism of `RigSObj`. -/
abbrev wHom : mayRigSObjKE P ⟶ mayRigSObjK P := rigHomW P

end StableAdams.SectionedFibrationClassification.CBar
