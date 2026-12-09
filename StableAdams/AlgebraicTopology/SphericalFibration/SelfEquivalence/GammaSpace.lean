module

public import StableAdams.AlgebraicTopology.GammaSpace.May.RigidSection.FixedSmashHom
public import StableAdams.AlgebraicTopology.SphericalFibration.SelfEquivalence.GradedPermutativeCategory
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The self-equivalence Γ-spaces with rigid sections

Instances of the k-native singular May construction (`maySingGamma`, `mayGradedK`, `mayRigSK`, `rigHomK`) on the
continuous fixed-smash action data, for arbitrary pointed simplicial `X`:

* `gradedMapK_id`, `gradedMapK_comp`, `rigHomK_id`, `rigHomK_comp`: functoriality of the
  construction on morphisms; `mayRigSObjK_special`: its Γ-spaces with rigid sections are special;
* `selfEqProj X : G_X(X) → G_X` (points forgotten, labels unchanged);
* **`BGXX X`**, **`BGX X`**: the special Γ-spaces with rigid sections `𝔅G_X(X)`, `𝔅G_X`; **`piX X`**: the projection
  `π(X)`, a morphism of Γ-spaces with rigid sections over `𝒩`.
-/

open CategoryTheory Opposite StableAdams.SectionedFibrationClassification StableAdams.GammaSpaceHomotopyTheory StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.ConnectiveComplexKTheory.ContData

noncomputable section

universe u

namespace StableAdams.ConnectiveComplexKTheory.MayGamma

/-! ### Functoriality of `rigHomK` -/

theorem gradedMapK_id (P : FixedSmashData.{u}) : gradedMapK (FixedSmashHom.id P) = GradedHom.id _ :=
  GradedHom.ext (maySingGammaMapK_id (P := P))

theorem gradedMapK_comp {P Q R : FixedSmashData.{u}} (φ : FixedSmashHom P Q) (ψ : FixedSmashHom Q R) :
    gradedMapK (φ.comp ψ) = (gradedMapK φ).comp (gradedMapK ψ) :=
  GradedHom.ext (maySingGammaMapK_comp φ ψ)

theorem rigHomK_id (P : FixedSmashData.{u}) : rigHomK (FixedSmashHom.id P) = RigSHom.id _ :=
  RigSHom.ext (gradedMapK_id P)

theorem rigHomK_comp {P Q R : FixedSmashData.{u}} (φ : FixedSmashHom P Q) (ψ : FixedSmashHom Q R) :
    rigHomK (φ.comp ψ) = (rigHomK φ).comp (rigHomK ψ) :=
  RigSHom.ext (gradedMapK_comp φ ψ)

/-- Every rigid-section Γ-space of the construction is special. -/
theorem mayRigSObjK_special (P : FixedSmashData.{u}) : (mayRigSObjK P).G.E.IsSpecial :=
  maySingGamma_isSpecial P.toKPermCat

/-! ### Self-equivalences -/

variable (X : SmashPow.PtSSet.{u})

/-- **The projection `G_X(X) → G_X`**: points forgotten, monoid labels unchanged. -/
def selfEqProj : FixedSmashHom (selfEqFixedSmash X) (selfEqDiscreteFixedSmash X) where
  fV _ _ := PUnit.unit
  fM _ := MonoidHom.id _
  continuous_fV _ := continuous_const
  continuous_fM _ := continuous_id
  fV_pt _ := rfl
  fV_act _ _ _ := rfl
  fV_tV _ _ _ _ := rfl
  fM_tM _ _ _ _ := rfl
  fM_s _ _ := rfl

/-- **`𝔅G_X(X)`**, the special Γ-space with rigid sections of the self-equivalence family. -/
abbrev BGXX : RigSObj.{u} := mayRigSObjK (selfEqFixedSmash X)

/-- **`𝔅G_X`**, the special Γ-space with rigid sections of the discrete-object family. -/
abbrev BGX : RigSObj.{u} := mayRigSObjK (selfEqDiscreteFixedSmash X)

/-- **The projection `π(X) : 𝔅G_X(X) → 𝔅G_X`**, a morphism of Γ-spaces with rigid sections over `𝒩`. -/
def piX : RigSHom (BGXX X).X (BGX X).X := rigHomK (selfEqProj X)

variable {F : Type u} [Field F] [TopologicalSpace F] [IsTopologicalDivisionRing F]

end StableAdams.ConnectiveComplexKTheory.MayGamma
