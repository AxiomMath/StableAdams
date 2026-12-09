/-
Copyright (c) 2026 AxiomMath. All rights reserved.
-/
module

public import StableAdams.AlgebraicGeometry.EtaleCohomology.InverseImage.Stalk
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.Coseparator

@[expose] public section

/-!
# Inverse images of abelian étale sheaves along arbitrary morphisms

For any morphism of schemes `f : X ⟶ Y`:

* `preservesLimits_directImage`: `f_*` preserves limits (they are computed on sections);
* **`isRightAdjoint_directImage_addCommGrp`**: `f_* : Sheaf X_ét Ab ⥤ Sheaf Y_ét Ab` has a left
  adjoint. This is the special adjoint functor theorem: `Sheaf X_ét Ab` is a Grothendieck abelian
  category (Mathlib), so it is complete, well-powered and has a coseparator;
* **`etInvImage f`** `= f^*`, with **`etInvImageAdj : f^* ⊣ f_*`**;
* **`etInvImageStalkIso`**: `(f^* G)_x̄ ≅ G_{f ∘ x̄}`, naturally in `G` (`pullbackStalkIso`, now
  with no hypothesis). This covers closed immersions `i`: the stalks of `i^* F` are those of `F`.
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry GrothendieckTopology

namespace StableAdams.EtaleHomotopyType

namespace Constructible

variable {X Y : Scheme.{u}} (f : X ⟶ Y)

instance preservesLimits_directImage :
    PreservesLimitsOfSize.{u, u} (directImage f AddCommGrpCat.{u}) := by
  have : PreservesLimitsOfSize.{u, u} (directImage f AddCommGrpCat.{u} ⋙
      sheafToPresheaf Y.smallEtaleTopology AddCommGrpCat.{u}) :=
    preservesLimits_of_natIso ((etPull f).sheafPushforwardContinuousCompSheafToPresheafIso
      AddCommGrpCat.{u} Y.smallEtaleTopology X.smallEtaleTopology).symm
  exact preservesLimits_of_reflects_of_preserves _ (sheafToPresheaf _ _)

/-- **Special adjoint functor theorem for `f_*`.** -/
instance isRightAdjoint_directImage_addCommGrp :
    (directImage f AddCommGrpCat.{u}).IsRightAdjoint := by
  have hX : IsGrothendieckAbelian.{u} (Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) :=
    inferInstance
  have hY : IsGrothendieckAbelian.{u} (Sheaf Y.smallEtaleTopology AddCommGrpCat.{u}) :=
    inferInstance
  have : LocallySmall.{u} (Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) := hX.locallySmall
  have : LocallySmall.{u} (Sheaf Y.smallEtaleTopology AddCommGrpCat.{u}) := hY.locallySmall
  have : WellPowered.{u} (Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) :=
    IsGrothendieckAbelian.wellPowered _
  have : HasLimitsOfSize.{u, u} (Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) :=
    IsGrothendieckAbelian.hasLimits _
  exact isRightAdjoint_of_preservesLimits_of_isCoseparating
    (isCoseparator_coseparator (Sheaf X.smallEtaleTopology AddCommGrpCat.{u})) _

/-- **The inverse image** `f^* : Sheaf Y_ét Ab ⥤ Sheaf X_ét Ab`. -/
abbrev etInvImage :
    Sheaf Y.smallEtaleTopology AddCommGrpCat.{u} ⥤ Sheaf X.smallEtaleTopology AddCommGrpCat.{u} :=
  (etPull f).sheafPullback AddCommGrpCat.{u} Y.smallEtaleTopology X.smallEtaleTopology

/-- **`f^* ⊣ f_*`.** -/
def etInvImageAdj : etInvImage f ⊣ directImage f AddCommGrpCat.{u} :=
  (etPull f).sheafAdjunctionContinuous AddCommGrpCat.{u} Y.smallEtaleTopology X.smallEtaleTopology

/-- **Stalks of the inverse image**: `(f^* G)_x̄ ≅ G_{f ∘ x̄}`, naturally in `G`. -/
def etInvImageStalkIso {Ω : Type u} [Field Ω] [IsSepClosed Ω] (xb : Spec (.of Ω) ⟶ X) :
    (Y.pointSmallEtale (xb ≫ f)).sheafFiber (A := AddCommGrpCat.{u}) ≅
      etInvImage f ⋙ (X.pointSmallEtale xb).sheafFiber :=
  pullbackStalkIso f xb AddCommGrpCat.{u}

end Constructible

end StableAdams.EtaleHomotopyType
