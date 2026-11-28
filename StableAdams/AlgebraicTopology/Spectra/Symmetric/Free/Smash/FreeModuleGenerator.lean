module

public import StableAdams.AlgebraicTopology.Spectra.Symmetric.Free.Smash.Generator
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.Tensor.Basic
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.Spectra.Symmetric.Free.SuspensionShift.WhiskerFreeSphere
import StableAdams.AlgebraicTopology.Spectra.Symmetric.Free.Smash.MixedDegreeGenerator
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Free modules over `𝕊`: generator formulas

* `fmhe_apply`, `freeModule_ext`: `freeModuleHomEquiv` is `fU ≫ (-).hom`; module maps out
  of a free module are determined on the free unit;
* `ι_fmhe`: the composite adjunct is the `F_k ⊣ ev_k` adjunct;
* `rhs_reduce`: a map out of `𝕊 ⊙ (F_bB ⊙ F_cK)` through `F_{b+c}(B ∧ K)` on the generator pair is the
  `F_{b+c}` adjunct.
-/

open CategoryTheory MonoidalCategory Limits

namespace StableAdams.ConnectiveComplexKTheory.SymStab

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymSp RelSmash ModLim
open scoped DayFunctor MonoidalCategory.ExternalProduct

local notation "𝔪" => FiniteBijection.mk
local notation "𝕊" => SymmetricSequence.sphere

lemma fmhe_apply {Y : SymmetricSequence.{0}} {M : SymmetricSpectrum} (g : freeModule 𝕊 Y ⟶ M) :
    freeModuleHomEquiv Y M g = GenFree.fU 𝕊 Y ≫ g.hom := by
  change (λ_ Y).inv ≫ (MonObj.one : 𝟙_ _ ⟶ 𝕊) ▷ Y ≫ g.hom = _
  exact (Category.assoc _ _ _).symm

/-- Module maps out of a free module are determined on the free unit. -/
lemma freeModule_ext {Y : SymmetricSequence.{0}} {M : SymmetricSpectrum}
    (f g : freeModule 𝕊 Y ⟶ M) (h : GenFree.fU 𝕊 Y ≫ f.hom = GenFree.fU 𝕊 Y ≫ g.hom) : f = g :=
  (freeModuleHomEquiv Y M).injective ((fmhe_apply f).trans (h.trans (fmhe_apply g).symm))

/-- The composite adjunct: `ι_k ≫ (freeModuleHomEquiv g)_k` is the `F_k ⊣ ev_k` adjunct. -/
lemma ι_fmhe (k : ℕ) (B : PointedSSet.{0}) {M : SymmetricSpectrum}
    (g : (freeSpectrum k).obj B ⟶ M) :
    Sigma.ι (fun _ : 𝔪 k ⟶ 𝔪 k => B) (𝟙 _) ≫ (freeModuleHomEquiv _ M g).natTrans.app (𝔪 k) =
      (freeSpectrumAdj k).homEquiv _ _ g := by
  rw [← fgen_comp_eq, fgen_eq]
  simp only [GenFree.fU]
  rfl

lemma rhs_reduce (b c : ℕ) (B K : PointedSSet.{0}) {M : SymmetricSpectrum}
    (g : (freeSpectrum (b + c)).obj (B ⊗ K) ⟶ M) :
    genPair b c B K ≫ (DayFunctor.η (fX b B) (fY c K)).app (𝔪 b, 𝔪 c) ≫
        (GenFree.fU 𝕊 ((seqFree b).obj B ⊗ (seqFree c).obj K) ≫
          ((freeModuleFunctor 𝕊).map (freeTensorIso b c B K).hom ≫ g).hom).natTrans.app (𝔪 b ⊗ 𝔪 c) =
      (freeSpectrumAdj (b + c)).homEquiv _ _ g := by
  have h1 : GenFree.fU 𝕊 ((seqFree b).obj B ⊗ (seqFree c).obj K) ≫
      ((freeModuleFunctor 𝕊).map (freeTensorIso b c B K).hom ≫ g).hom =
      (freeTensorIso b c B K).hom ≫ (GenFree.fU 𝕊 ((seqFree (b + c)).obj (B ⊗ K)) ≫ g.hom) :=
    (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ g.hom) (fU_natural (freeTensorIso b c B K).hom)).trans (Category.assoc _ _ _))
  rw [h1, DayFunctor.comp_natTrans, NatTrans.comp_app, reassoc_of% fTI_gen]
  exact (congrArg (fun φ : (freeSpectrum (b + c)).obj (B ⊗ K) ⟶ M =>
    Sigma.ι (fun _ : 𝔪 (b + c) ⟶ 𝔪 (b + c) => B ⊗ K) (𝟙 _) ≫
      (freeModuleHomEquiv _ M φ).natTrans.app (𝔪 (b + c))) rfl).trans
    ((congrArg (fun ψ => Sigma.ι (fun _ : 𝔪 (b + c) ⟶ 𝔪 (b + c) => B ⊗ K) (𝟙 _) ≫
      ψ.natTrans.app (𝔪 (b + c))) (fmhe_apply g)).symm.trans (ι_fmhe _ _ g))

end StableAdams.ConnectiveComplexKTheory.SymStab
