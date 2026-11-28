module

public import Mathlib.CategoryTheory.Monoidal.PushoutProduct
public import Mathlib.Tactic.Linter.HaveILetI
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.Defs
import Mathlib.Combinatorics.SimpleGraph.Prod
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.Monoidal.StablePushoutProduct
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Smashing with a cofibrant spectrum preserves stable trivial cofibrations

* `ppInitIso'`, `ppInitIso` (generic, monoidal closed braided with pushouts): `(∅ ⟶ W) □ X ≅ W ◁ X`
  and `X □ (∅ ⟶ W) ≅ X ▷ W`, the non-cartesian forms of Mathlib's `isInitialIso'`/`isInitialIso` (`I ⊗ W` is initial because `- ⊗ W` is a left
  adjoint).
* **`whiskerLeft_llp_genJ`**, **`whiskerLeft_llp_genJp`**: for a projectively cofibrant `X` and a
  `J`- (resp. `J_p`-)cofibration `g`, `X ◁ g` is a `J`- (resp. `J_p`-)cofibration;
  `whiskerRight_llp_genJ` is the same for `g ▷ X` and `J`.
* `whiskerRight_WOmega`: for a projectively cofibrant `X` and a `J`-cofibration `g`,
  `g ▷ X ∈ W_Ω` (the cofibrant case of the monoid axiom).
-/

open CategoryTheory MonoidalCategory Limits MorphismProperty MonoidalCategory.Arrow

namespace StableAdams.ConnectiveComplexKTheory.SymStab

section generic

variable {C : Type*} [Category C] [MonoidalCategory C] [BraidedCategory C] [MonoidalClosed C]
  [HasPushouts C]

/-- `W ⊗ I` is initial for initial `I`. -/
noncomputable def tensorInitial (W : C) {I : C} (i : IsInitial I) : IsInitial (W ⊗ I) := by
  haveI := (ihom.adjunction W).leftAdjoint_preservesColimits
  exact i.isInitialObj (tensorLeft W) I

/-- `I ⊗ W` is initial for initial `I`. -/
noncomputable def initialTensor (W : C) {I : C} (i : IsInitial I) : IsInitial (I ⊗ W) :=
  (tensorInitial W i).ofIso (β_ W I)

set_option backward.defeqAttrib.useBackward true in
/-- `(∅ ⟶ W) □ X ≅ W ◁ X`. -/
noncomputable def ppInitIso' (X : CategoryTheory.Arrow C) {I : C} (i : IsInitial I) {W : C} :
    (CategoryTheory.Arrow.mk (i.to W) □ X) ≅ CategoryTheory.Arrow.mk (W ◁ X.hom) :=
  haveI : IsIso (I ◁ X.hom) :=
    isIso_of_isInitial (initialTensor _ i) (initialTensor _ i) _
  haveI : IsPushout (i.to W ▷ _) (I ◁ X.hom) (𝟙 _) ((initialTensor _ i).to _) :=
    .of_vert_isIso (sq := ⟨(initialTensor _ i).hom_ext ..⟩)
  CategoryTheory.Arrow.isoMk' _ _ this.isoPushout.symm (Iso.refl _)
    (pushout.hom_ext (by simp [pushout.inl_desc]) ((initialTensor _ i).hom_ext _ _))

set_option backward.defeqAttrib.useBackward true in
/-- `X □ (∅ ⟶ W) ≅ X ▷ W`. -/
noncomputable def ppInitIso (X : CategoryTheory.Arrow C) {I : C} (i : IsInitial I) {W : C} :
    (X □ CategoryTheory.Arrow.mk (i.to W)) ≅ CategoryTheory.Arrow.mk (X.hom ▷ W) :=
  haveI : IsIso (X.hom ▷ I) :=
    isIso_of_isInitial (tensorInitial _ i) (tensorInitial _ i) _
  haveI : IsPushout (X.hom ▷ I) (_ ◁ i.to W) ((tensorInitial _ i).to _) (𝟙 _) :=
    .of_horiz_isIso (sq := ⟨(tensorInitial _ i).hom_ext ..⟩)
  CategoryTheory.Arrow.isoMk' _ _ this.isoPushout.symm (Iso.refl _)
    (pushout.hom_ext ((tensorInitial _ i).hom_ext ..) (by simp [pushout.inr_desc]))

end generic

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymSp StableAdams.SectionedFibrationClassification.SymSp.ProjLevel StableAdams.SectionedFibrationClassification.SymStab

/-- **`X ◁ g` is a `J`-cofibration** for cofibrant `X` and a `J`-cofibration `g`. -/
theorem whiskerLeft_llp_genJ {X : SymmetricSpectrum} (hX : genI.rlp.llp (initial.to X))
    {K L : SymmetricSpectrum} (g : K ⟶ L) (hg : J.rlp.llp g) : J.rlp.llp (X ◁ g) := by
  have h := pp_llp_genJ (initialIsInitial.to X) g hX hg
  exact (MorphismProperty.arrow_mk_iso_iff (J.rlp.llp)
    (ppInitIso' (CategoryTheory.Arrow.mk g) initialIsInitial (W := X))).1 h

/-- **`X ◁ g` is a `J_p`-cofibration** for cofibrant `X` and a `J_p`-cofibration `g`. -/
theorem whiskerLeft_llp_genJp (p : ℕ) {X : SymmetricSpectrum} (hX : genI.rlp.llp (initial.to X))
    {K L : SymmetricSpectrum} (g : K ⟶ L) (hg : (Jp p).rlp.llp g) : (Jp p).rlp.llp (X ◁ g) := by
  have h := pp_llp_genJp p (initialIsInitial.to X) g hX hg
  exact (MorphismProperty.arrow_mk_iso_iff ((Jp p).rlp.llp)
    (ppInitIso' (CategoryTheory.Arrow.mk g) initialIsInitial (W := X))).1 h

/-- **`g ▷ X` is a `J`-cofibration** for cofibrant `X` and a `J`-cofibration `g`. -/
theorem whiskerRight_llp_genJ {X : SymmetricSpectrum} (hX : genI.rlp.llp (initial.to X))
    {K L : SymmetricSpectrum} (g : K ⟶ L) (hg : J.rlp.llp g) : J.rlp.llp (g ▷ X) := by
  have h := pp_llp_genJ_left g (initialIsInitial.to X) hg hX
  exact (MorphismProperty.arrow_mk_iso_iff (J.rlp.llp)
    (ppInitIso (CategoryTheory.Arrow.mk g) initialIsInitial (W := X))).1 h

theorem whiskerRight_WOmega {X : SymmetricSpectrum} (hX : genI.rlp.llp (initial.to X))
    {K L : SymmetricSpectrum} (g : K ⟶ L) (hg : J.rlp.llp g) : WOmega (g ▷ X) :=
  llp_rlp_genJ_le_WOmega _ (whiskerRight_llp_genJ hX g hg)

end StableAdams.ConnectiveComplexKTheory.SymStab
