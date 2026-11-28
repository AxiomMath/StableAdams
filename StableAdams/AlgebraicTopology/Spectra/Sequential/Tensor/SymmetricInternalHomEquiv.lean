module

public import StableAdams.AlgebraicTopology.Spectra.Sequential.Tensor.FreeSmashIso
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.SequentialComparison.EnrichedAdjunction.TensorHomEquiv
import Mathlib.CategoryTheory.EffectiveEpi.Comp
import Mathlib.CategoryTheory.ExtremalEpi
import Mathlib.Tactic.Lemma
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory MonoidalCategory Limits MonoidalClosed
attribute [-instance] CategoryTheory.catToReflQuiver
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace StableAdams.SequentialSpectrumTensor.SequentialToSymmetricSmash
open StableAdams.SectionedFibrationClassification.SymSp StableAdams.SectionedFibrationClassification.SymSp.VEnr
open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra ProjLevel
open StableAdams.GammaSpaceHomotopyTheory (Spectrum ptCircle PtSSet)

abbrev pointFree (K : PtSSet.{0}) : SymmetricSpectrum :=
  (freeSpectrum 0).obj (pointP K)

noncomputable def pKapX (X : Spectrum.{0}) (n : ℕ) (K : PtSSet.{0}) :
    (Lfree n).obj (X.E n) ⊗ pointFree K ≅ (Lfree n).obj ((tensor X K).E n) :=
  pKap n (X.E n) K

noncomputable def pKapEq (X : Spectrum.{0}) (n : ℕ) (K : PtSSet.{0}) (Z : SymmetricSpectrum) :
    ((Lfree n).obj (X.E n) ⊗ pointFree K ⟶ Z) ≃ ((Lfree n).obj ((tensor X K).E n) ⟶ Z) where
  toFun f := (pKapX X n K).inv ≫ f
  invFun g := (pKapX X n K).hom ≫ g
  left_inv f := by simp
  right_inv g := by simp

noncomputable def pTauE (X : Spectrum.{0}) (n : ℕ) (K : PtSSet.{0}) (Z : SymmetricSpectrum) :
    (X.E n ⟶ (Rlev n).obj ((ihom (pointFree K)).obj Z)) ≃
      ((tensor X K).E n ⟶ (Rlev n).obj Z) :=
  ((adjN n).homEquiv _ _).symm.trans ((tEq (pointFree K) _ Z).trans
    ((pKapEq X n K Z).trans ((adjN n).homEquiv _ _)))

lemma pTauE_apply (X : Spectrum.{0}) (n : ℕ) (K : PtSSet.{0}) (Z : SymmetricSpectrum)
    (g : X.E n ⟶ (Rlev n).obj ((ihom (pointFree K)).obj Z)) :
    pTauE X n K Z g = (adjN n).homEquiv _ _ ((pKapX X n K).inv ≫
      tEq (pointFree K) _ Z (((adjN n).homEquiv _ _).symm g)) := rfl

lemma pKap_sigma' (X : Spectrum.{0}) (n : ℕ) (K : PtSSet.{0}) :
    (pKap' n (X.E n) K).inv ≫ ((Lfree (n + 1)).map (X.σ n) ▷ pointFree K) =
      (Lfree (n + 1)).map ((tensor X K).σ n) ≫ (pKapX X (n + 1) K).inv :=
  iso_sq (pKap' n (X.E n) K) (pKapX X (n + 1) K) _ _ (pKap_sigma X n K)

lemma pKap_shift' (X : Spectrum.{0}) (n : ℕ) (K : PtSSet.{0}) :
    (pKap' n (X.E n) K).inv ≫ (shiftA n (X.E n) ▷ pointFree K) =
      shiftA n ((tensor X K).E n) ≫ (pKapX X n K).inv :=
  iso_sq (pKap' n (X.E n) K) (pKapX X n K) _ _ (pKap_shift n (X.E n) K)

lemma pFree_comm_iff (X : Spectrum.{0}) (n : ℕ) (K : PtSSet.{0}) {Z : SymmetricSpectrum}
    (h₀ : (Lfree n).obj (X.E n) ⟶ (ihom (pointFree K)).obj Z)
    (h₁ : (Lfree (n + 1)).obj (X.E (n + 1)) ⟶ (ihom (pointFree K)).obj Z) :
    ((Lfree (n + 1)).map (X.σ n) ≫ h₁ = shiftMap X n ≫ h₀) ↔
      ((Lfree (n + 1)).map ((tensor X K).σ n) ≫ (pKapX X (n + 1) K).inv ≫
          tEq (pointFree K) _ Z h₁ =
        shiftMap (tensor X K) n ≫ (pKapX X n K).inv ≫ tEq (pointFree K) _ Z h₀) := by
  rw [shiftMap_eq, shiftMap_eq, ← (tEq (pointFree K) _ Z).injective.eq_iff, tEq_natural, tEq_natural,
    ← cancel_epi (pKap' n (X.E n) K).inv, ← Category.assoc, ← Category.assoc, pKap_sigma',
    pKap_shift']
  exact Iff.of_eq (congrArg₂ _ (Category.assoc _ _ _) (Category.assoc _ _ _))

theorem pComm_tau (X : Spectrum.{0}) (n : ℕ) (K : PtSSet.{0}) (Z : SymmetricSpectrum)
    (g₀ : X.E n ⟶ (Rlev n).obj ((ihom (pointFree K)).obj Z))
    (g₁ : X.E (n + 1) ⟶ (Rlev (n + 1)).obj ((ihom (pointFree K)).obj Z)) :
    (X.σ n ≫ g₁ = PtSSet.smashMap (𝟙 _) g₀ ≫ forgetσ ((ihom (pointFree K)).obj Z) n) ↔
      ((tensor X K).σ n ≫ pTauE X (n + 1) K Z g₁ =
        PtSSet.smashMap (𝟙 _) (pTauE X n K Z g₀) ≫ forgetσ Z n) := by
  have e₀ := ((adjN n).homEquiv _ _).apply_symm_apply g₀
  have e₁ := ((adjN (n + 1)).homEquiv _ _).apply_symm_apply g₁
  conv_lhs => rw [← e₀, ← e₁]
  rw [comm_iff, pTauE_apply, pTauE_apply, comm_iff]
  exact pFree_comm_iff X n K _ _

noncomputable def pLevelEquiv (X : Spectrum.{0}) (K : PtSSet.{0}) (Z : SymmetricSpectrum) :
    (X ⟶ forgetSeq.obj ((ihom (pointFree K)).obj Z)) ≃ (tensor X K ⟶ forgetSeq.obj Z) where
  toFun f := ⟨fun n => pTauE X n K Z (f.f n),
    fun n => (pComm_tau X n K Z (f.f n) (f.f (n + 1))).1 (f.comm n)⟩
  invFun g := ⟨fun n => (pTauE X n K Z).symm (g.f n), fun n => by
    have h := (pComm_tau X n K Z ((pTauE X n K Z).symm (g.f n))
      ((pTauE X (n + 1) K Z).symm (g.f (n + 1)))).2
    refine h ?_
    have e₀ := (pTauE X n K Z).apply_symm_apply (g.f n)
    have e₁ := (pTauE X (n + 1) K Z).apply_symm_apply (g.f (n + 1))
    exact (congrArg₂ (fun a b => (tensor X K).σ n ≫ a = PtSSet.smashMap (𝟙 _) b ≫
      forgetσ Z n) e₁ e₀).mpr (g.comm n)⟩
  left_inv f := Spectrum.hom_ext fun n => (pTauE X n K Z).symm_apply_apply (f.f n)
  right_inv g := Spectrum.hom_ext fun n => (pTauE X n K Z).apply_symm_apply (g.f n)

lemma pLevelEquiv_f (X : Spectrum.{0}) (K : PtSSet.{0}) (Z : SymmetricSpectrum)
    (f : X ⟶ forgetSeq.obj ((ihom (pointFree K)).obj Z)) (n : ℕ) :
    (pLevelEquiv X K Z f).f n = pTauE X n K Z (f.f n) := rfl

noncomputable def pVTensorEquiv (X : Spectrum.{0}) (K : PtSSet.{0}) (Z : SymmetricSpectrum) :
    (forgetSeqLeft.obj X ⊗ pointFree K ⟶ Z) ≃ (tensor X K ⟶ forgetSeq.obj Z) :=
  (tEq (pointFree K) _ Z).symm.trans ((forgetSeqAdj.homEquiv X _).trans (pLevelEquiv X K Z))

theorem pVTensorEquiv_f (X : Spectrum.{0}) (K : PtSSet.{0}) (Z : SymmetricSpectrum)
    (g : forgetSeqLeft.obj X ⊗ pointFree K ⟶ Z) (n : ℕ) :
    (pVTensorEquiv X K Z g).f n =
      (adjN n).homEquiv _ _ ((pKapX X n K).inv ≫ (vι X n ▷ pointFree K) ≫ g) := by
  rw [pVTensorEquiv, Equiv.trans_apply, Equiv.trans_apply, pLevelEquiv_f, forgetSeqAdj_homEquiv_f, pTauE_apply, Equiv.symm_apply_apply, tEq_natural,
    Equiv.apply_symm_apply]

lemma pKapX_inv_natural_left {X X' : Spectrum.{0}} (e : X' ⟶ X) (n : ℕ) (K : PtSSet.{0}) :
    (pKapX X' n K).inv ≫ ((Lfree n).map (e.f n) ▷ pointFree K) =
      (Lfree n).map (PtSSet.smashMap (e.f n) (𝟙 _)) ≫ (pKapX X n K).inv :=
  iso_sq (pKapX X' n K) (pKapX X n K) ((Lfree n).map (e.f n) ▷ pointFree K)
    ((Lfree n).map (PtSSet.smashMap (e.f n) (𝟙 _))) (pKap_natural_left n (e.f n) K)

theorem pVTensorEquiv_natZ (X : Spectrum.{0}) (K : PtSSet.{0}) {Z Z' : SymmetricSpectrum}
    (g : forgetSeqLeft.obj X ⊗ pointFree K ⟶ Z) (ψ : Z ⟶ Z') :
    pVTensorEquiv X K Z' (g ≫ ψ) = pVTensorEquiv X K Z g ≫ forgetSeq.map ψ := by
  refine Spectrum.hom_ext fun n => ?_
  rw [spec_comp_f, pVTensorEquiv_f, pVTensorEquiv_f, adjN_homEquiv_forgetSeq, Category.assoc,
    Category.assoc]

theorem pVTensorEquiv_natX {X X' : Spectrum.{0}} (e : X' ⟶ X) (K : PtSSet.{0}) (Z : SymmetricSpectrum)
    (g : forgetSeqLeft.obj X ⊗ pointFree K ⟶ Z) :
    pVTensorEquiv X' K Z ((forgetSeqLeft.map e ▷ pointFree K) ≫ g) =
      tensorMap e K ≫ pVTensorEquiv X K Z g := by
  refine Spectrum.hom_ext fun n => ?_
  rw [spec_comp_f, pVTensorEquiv_f, pVTensorEquiv_f, natX_abs _ _ _ _ (vι_forgetSeqLeft_map e n) _ _ _
    (pKapX_inv_natural_left e n K)]
  exact (adjN n).homEquiv_naturality_left _ _

end StableAdams.SequentialSpectrumTensor.SequentialToSymmetricSmash
