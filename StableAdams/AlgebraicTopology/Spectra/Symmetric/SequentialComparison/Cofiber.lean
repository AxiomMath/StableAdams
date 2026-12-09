module

public import StableAdams.AlgebraicTopology.Spectra.Sequential.MappingCone.Basic
public import StableAdams.AlgebraicTopology.Spectra.Sequential.StableHomotopyGroup.Product.Finite
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.SequentialComparison.LeftAdjoint
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.Defs
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.ModelCategory.BousfieldFriedlander.Strict.ModelStructure
import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableEquivalence.Cofiber.CofiberOfEquivalence
import StableAdams.AlgebraicTopology.Spectra.Symmetric.SequentialComparison.KenBrown
import StableAdams.AlgebraicTopology.Spectra.Symmetric.SequentialComparison.DerivedUnit.Truncation
import StableAdams.AlgebraicTopology.Spectra.Symmetric.SequentialComparison.LeftAdjointPushout
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# `V` carries the actual sequential mapping cone to the derived cofiber of `V i`

For strictly cofibrant `A` and a strict cofibration `i : A ⟶ B` of sequential spectra, with the actual
mapping cone `mappingCone i = B ⊔_A cone A` (`SequentialCone`, `cone A = A ∧ I`, inclusion at
the vertex `0`, interval cocone) and the strict cofiber `seqCofiber i = B ⊔_A 0`:

* `kappa i : mappingCone i ⟶ seqCofiber i`, collapsing the cone (the literal structural maps `inl`/`inr`);
* `kappa_isPushout`: `seqCofiber i = mappingCone i ⊔_{cone A} 0` (pasting);
* `inr_cof`: `cone A ⟶ mappingCone i` is a strict cofibration (cobase change of `i`);
* **`V_kappa_WOmega`**: `V (kappa i)` is a stable equivalence of symmetric spectra: `V` preserves the pushout,
  `V(cone A ⟶ mappingCone i)` is a level monomorphism (`V` left Quillen), `V(cone A ⟶ 0)` lies in `W_Ω`
  (`cone A ⟶ 0` level weak between strictly cofibrant spectra; Ken Brown for `V`), and cobase change along
  a level monomorphism preserves `W_Ω`;
* `V_cofiber_isPushout`, `V_i_cof`, `V_A_cof`: `V(seqCofiber i)` is the strict cofiber of the projective
  cofibration `V i` between projectively cofibrant spectra, i.e. the derived cofiber of `V i`;
* `kappa_natural`: naturality of `kappa` in maps of arrows.
-/

open CategoryTheory Limits HomotopicalAlgebra

noncomputable section

namespace StableAdams.ConnectiveComplexKTheory.SymStab.VUCofiber

open StableAdams.GammaSpaceHomotopyTheory (Spectrum PtSSet)
open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymSp StableAdams.SectionedFibrationClassification.SymSp.ProjLevel StableAdams.SectionedFibrationClassification.SymStab
open StableAdams.ConnectiveComplexKTheory.SymStab StableAdams.SequentialMappingCone.SequentialCone

attribute [-instance] CategoryTheory.catToReflQuiver
attribute [local instance] StableAdams.GammaSpaceHomotopyTheory.StrictSequentialSpectrumModel.StrictModel.categoryWithWeakEquivalences
  StableAdams.GammaSpaceHomotopyTheory.StrictSequentialSpectrumModel.StrictModel.categoryWithFibrations StableAdams.GammaSpaceHomotopyTheory.StrictSequentialSpectrumModel.StrictModel.categoryWithCofibrations
  StableAdams.GammaSpaceHomotopyTheory.StrictSequentialSpectrumModel.StrictModel.strictModel

variable {A B : Spectrum.{0}} (i : A ⟶ B)

/-- The strict cofiber `B ⊔_A 0`. -/
abbrev seqCofiber : Spectrum.{0} := pushout i (Spectrum.toZero A)

lemma kappa_cond : i ≫ pushout.inl i (Spectrum.toZero A) =
    inclusion A ≫ Spectrum.toZero (cone A) ≫ pushout.inr i (Spectrum.toZero A) := by
  rw [← Category.assoc, Spectrum.toZero_ext (inclusion A ≫ Spectrum.toZero (cone A)), pushout.condition]

/-- **The cone collapse** `mappingCone i ⟶ seqCofiber i`. -/
def kappa : mappingCone i ⟶ seqCofiber i :=
  pushout.desc (pushout.inl i (Spectrum.toZero A)) (Spectrum.toZero (cone A) ≫ pushout.inr i (Spectrum.toZero A))
    (kappa_cond i)

lemma inl_kappa : pushout.inl i (inclusion A) ≫ kappa i = pushout.inl i (Spectrum.toZero A) :=
  pushout.inl_desc _ _ _

lemma inr_kappa : pushout.inr i (inclusion A) ≫ kappa i =
    Spectrum.toZero (cone A) ≫ pushout.inr i (Spectrum.toZero A) :=
  pushout.inr_desc _ _ _

/-- `seqCofiber i = mappingCone i ⊔_{cone A} 0`. -/
theorem kappa_isPushout : IsPushout (pushout.inr i (inclusion A)) (Spectrum.toZero (cone A)) (kappa i)
    (pushout.inr i (Spectrum.toZero A)) := by
  have s := (IsPushout.of_hasPushout i (inclusion A)).flip
  have e : Spectrum.toZero (cone A) ≫ pushout.inr i (Spectrum.toZero A) =
      pushout.inr i (inclusion A) ≫ kappa i := (inr_kappa i).symm
  have big : IsPushout (inclusion A ≫ Spectrum.toZero (cone A)) i (pushout.inr i (Spectrum.toZero A))
      (pushout.inl i (inclusion A) ≫ kappa i) := by
    rw [Spectrum.toZero_ext (inclusion A ≫ Spectrum.toZero (cone A)), inl_kappa]
    exact (IsPushout.of_hasPushout i (Spectrum.toZero A)).flip
  exact ((IsPushout.paste_horiz_iff s e).1 big).flip

theorem inr_cof (hi : Spectrum.IsStrictCofibration i) :
    Spectrum.IsStrictCofibration (pushout.inr i (inclusion A)) :=
  (cofibrations Spectrum.{0}).of_isPushout (IsPushout.of_hasPushout i (inclusion A)).flip hi

theorem cone_cof (hA : Spectrum.IsStrictCofibration (Spectrum.fromZero A)) :
    Spectrum.IsStrictCofibration (initial.to (cone A)) :=
  Trunc.isStrictCofibration_initial_of_fromZero _ (cone_strict_cofibrant A hA)

theorem zero_cof : Spectrum.IsStrictCofibration (initial.to (Spectrum.zero : Spectrum.{0})) := by
  apply Trunc.isStrictCofibration_initial_of_fromZero
  rw [Spectrum.fromZero_ext (Spectrum.fromZero Spectrum.zero) |>.trans
    (Spectrum.fromZero_ext (𝟙 Spectrum.zero)).symm]
  exact Spectrum.isStrictCofibration_id _

/-- `V(cone A ⟶ 0)` is a stable equivalence. -/
theorem V_cone_WOmega (hA : Spectrum.IsStrictCofibration (Spectrum.fromZero A)) :
    WOmega (forgetSeqLeft.map (Spectrum.toZero (cone A))) :=
  V_map_WOmega_of_stable _ (cone_cof hA) zero_cof
    (Spectrum.isStableWeakEquivalence_of_isLevelWeakEquivalence (cone_level_weak A))

/-- **`V` of the cone collapse is a stable equivalence.** -/
theorem V_kappa_WOmega (hA : Spectrum.IsStrictCofibration (Spectrum.fromZero A))
    (hi : Spectrum.IsStrictCofibration i) : WOmega (forgetSeqLeft.map (kappa i)) := by
  have hm : levelMono (forgetSeqLeft.map (pushout.inr i (inclusion A))) :=
    genI_cof_levelMono _ (V_cof _ (seqLevelT_llp_of_isStrictCofibration _ (inr_cof i hi)))
  exact WOmega_cofiberMap_of_WOmega hm (SequentialToSymmetricPushouts.V_isPushout (kappa_isPushout i)) (V_cone_WOmega hA)

/-- `V(seqCofiber i)` is the strict cofiber of `V i`. -/
theorem V_cofiber_isPushout : IsPushout (forgetSeqLeft.map i) (forgetSeqLeft.map (Spectrum.toZero A))
    (forgetSeqLeft.map (pushout.inl i (Spectrum.toZero A))) (forgetSeqLeft.map (pushout.inr i (Spectrum.toZero A))) :=
  SequentialToSymmetricPushouts.V_isPushout (IsPushout.of_hasPushout i (Spectrum.toZero A))

/-- `V i` is a projective cofibration. -/
theorem V_i_cof (hi : Spectrum.IsStrictCofibration i) : genI.rlp.llp (forgetSeqLeft.map i) :=
  V_cof _ (seqLevelT_llp_of_isStrictCofibration _ hi)

/-- `V A` is projectively cofibrant. -/
theorem V_A_cof (hA : Spectrum.IsStrictCofibration (Spectrum.fromZero A)) :
    genI.rlp.llp (initial.to (forgetSeqLeft.obj A)) :=
  V_cof_initial_of_strict (Trunc.isStrictCofibration_initial_of_fromZero _ hA)

/-- The actual mapping cone of a strict cofibration from a strictly cofibrant spectrum is strictly cofibrant. -/
theorem mappingCone_cof (hA : Spectrum.IsStrictCofibration (Spectrum.fromZero A))
    (hi : Spectrum.IsStrictCofibration i) :
    Spectrum.IsStrictCofibration (initial.to (mappingCone i)) := by
  rw [initial.hom_ext (initial.to (mappingCone i)) (initial.to (cone A) ≫ pushout.inr i (inclusion A))]
  exact (cofibrations Spectrum.{0}).comp_mem _ _ (cone_cof hA) (inr_cof i hi)

end StableAdams.ConnectiveComplexKTheory.SymStab.VUCofiber
