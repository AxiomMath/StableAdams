module

public import StableAdams.AlgebraicTopology.Spectra.Sequential.Tensor.SymmetricSmashIso
public import StableAdams.AlgebraicTopology.Spectra.Sequential.MappingCone.Basic
import StableAdams.AlgebraicTopology.Spectra.Symmetric.SequentialComparison.LeftAdjointPushout
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The image of the actual mapping cone is the symmetric tensor mapping cone

The sequential cone `cone A = A ∧ I` is literally the pointed tensor `tensor A pointedInterval`,
so the left Quillen functor `V`, through its pointed tensor comparison
`vTensorIso`, carries it to `V A ⊗ pointFree I`:

* `coneTensorIso A : V (cone A) ≅ V A ⊗ pointFree pointedInterval`;
* `symIncl A : V A ⟶ V A ⊗ pointFree I`, the image of the vertex inclusion;
* `symMappingCone i = V B ⊔_{V A} (V A ⊗ pointFree I)`, the symmetric tensor mapping cone of `V i`;
* `vMappingConeIso i : V (mappingCone i) ≅ symMappingCone i` (`V` preserves the literal pushout), with the
  two structural maps (`inl_vMappingConeIso`, `inr_vMappingConeIso`).
-/

open CategoryTheory Limits MonoidalCategory HomotopicalAlgebra

noncomputable section

namespace StableAdams.ConnectiveComplexKTheory.SymStab.VUCofiberTensor

open StableAdams.GammaSpaceHomotopyTheory (Spectrum PtSSet)
open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymSp StableAdams.SectionedFibrationClassification.SymSp.ProjLevel
open StableAdams.SectionedFibrationClassification.SymSp.VEnr
open StableAdams.SequentialSpectrumTensor.SequentialToSymmetricSmash (pointFree)
open StableAdams.ConnectiveComplexKTheory.SymStab StableAdams.SequentialMappingCone.SequentialCone

attribute [-instance] CategoryTheory.catToReflQuiver
set_option backward.isDefEq.respectTransparency false

/-- `V (cone A) ≅ V A ⊗ pointFree I`, by the pointed tensor comparison of `V`. -/
def coneTensorIso (A : Spectrum.{0}) :
    forgetSeqLeft.obj (cone A) ≅ forgetSeqLeft.obj A ⊗ pointFree pointedInterval :=
  (StableAdams.SequentialSpectrumTensor.SequentialToSymmetricSmash.vTensorIso pointedInterval).app A

/-- The image of the vertex inclusion `A ⟶ cone A`. -/
def symIncl (A : Spectrum.{0}) : forgetSeqLeft.obj A ⟶ forgetSeqLeft.obj A ⊗ pointFree pointedInterval :=
  forgetSeqLeft.map (inclusion A) ≫ (coneTensorIso A).hom

variable {A B : Spectrum.{0}} (i : A ⟶ B)

/-- The symmetric tensor mapping cone of `V i`. -/
abbrev symMappingCone : SymmetricSpectrum := pushout (forgetSeqLeft.map i) (symIncl A)

theorem V_mappingCone_isPushout :
    IsPushout (forgetSeqLeft.map i) (symIncl A) (forgetSeqLeft.map (pushout.inl i (inclusion A)))
      ((coneTensorIso A).inv ≫ forgetSeqLeft.map (pushout.inr i (inclusion A))) := by
  have h := SequentialToSymmetricPushouts.V_isPushout (IsPushout.of_hasPushout i (inclusion A))
  refine IsPushout.of_iso h (Iso.refl _) (Iso.refl _) (coneTensorIso A) (Iso.refl _) ?_ ?_ ?_ ?_
  · simp
  · simp [symIncl]
  · simp
  · simp

/-- **`V` of the actual mapping cone is the symmetric tensor mapping cone.** -/
def vMappingConeIso : forgetSeqLeft.obj (mappingCone i) ≅ symMappingCone i :=
  (V_mappingCone_isPushout i).isoPushout

theorem inl_vMappingConeIso :
    forgetSeqLeft.map (pushout.inl i (inclusion A)) ≫ (vMappingConeIso i).hom =
      pushout.inl (forgetSeqLeft.map i) (symIncl A) :=
  IsPushout.inl_isoPushout_hom _

theorem inr_vMappingConeIso :
    ((coneTensorIso A).inv ≫ forgetSeqLeft.map (pushout.inr i (inclusion A))) ≫ (vMappingConeIso i).hom =
      pushout.inr (forgetSeqLeft.map i) (symIncl A) :=
  IsPushout.inr_isoPushout_hom _

end StableAdams.ConnectiveComplexKTheory.SymStab.VUCofiberTensor
