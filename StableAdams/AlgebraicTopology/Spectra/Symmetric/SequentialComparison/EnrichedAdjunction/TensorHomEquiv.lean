module

public import StableAdams.AlgebraicTopology.Spectra.Symmetric.SequentialComparison.EnrichedAdjunction.TensorHomEquivLevel
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# `Hom(VX ∧_𝕊 F₀(K₊), Z) ≃ Hom(X ⊗ K, UZ)`, natural in `X` and `K`

* `levelEquiv X K Z : (X ⟶ U F_𝕊(M, Z)) ≃ (X ⊗ K ⟶ UZ)`, levelwise `tauE`;
* **`vTensorEquiv X K Z : (VX ∧_𝕊 F₀(K₊) ⟶ Z) ≃ (X ⊗ K ⟶ UZ)`** and its level formula
  `vTensorEquiv_f`;
* naturality in `K` (`vTensorEquiv_natK`) and in `X` (`vTensorEquiv_natX`), from
  `vι_forgetSeqLeft_map : ι_n ≫ V e = L_n(e_n) ≫ ι_n`.
-/

open CategoryTheory MonoidalCategory Limits MonoidalClosed

attribute [-instance] CategoryTheory.catToReflQuiver

namespace StableAdams.SectionedFibrationClassification.SymSp

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra ProjLevel
open StableAdams.GammaSpaceHomotopyTheory (Spectrum ptCircle PtSSet)

namespace VEnr

/-- The levelwise bijection of spectrum maps. -/
noncomputable def levelEquiv (X : Spectrum.{0}) (K : SSet.{0}) (Z : SymmetricSpectrum) :
    (X ⟶ forgetSeq.obj ((ihom (Mk K)).obj Z)) ≃ (Spectrum.tensor X K ⟶ forgetSeq.obj Z) where
  toFun f := ⟨fun n => tauE X n K Z (f.f n),
    fun n => (comm_tau X n K Z (f.f n) (f.f (n + 1))).1 (f.comm n)⟩
  invFun g := ⟨fun n => (tauE X n K Z).symm (g.f n), fun n => by
    have h := (comm_tau X n K Z ((tauE X n K Z).symm (g.f n))
      ((tauE X (n + 1) K Z).symm (g.f (n + 1)))).2
    refine h ?_
    have e₀ := (tauE X n K Z).apply_symm_apply (g.f n)
    have e₁ := (tauE X (n + 1) K Z).apply_symm_apply (g.f (n + 1))
    exact (congrArg₂ (fun a b => (Spectrum.tensor X K).σ n ≫ a = PtSSet.smashMap (𝟙 _) b ≫
      forgetσ Z n) e₁ e₀).mpr (g.comm n)⟩
  left_inv f := Spectrum.hom_ext fun n => (tauE X n K Z).symm_apply_apply (f.f n)
  right_inv g := Spectrum.hom_ext fun n => (tauE X n K Z).apply_symm_apply (g.f n)

lemma levelEquiv_f (X : Spectrum.{0}) (K : SSet.{0}) (Z : SymmetricSpectrum)
    (f : X ⟶ forgetSeq.obj ((ihom (Mk K)).obj Z)) (n : ℕ) :
    (levelEquiv X K Z f).f n = tauE X n K Z (f.f n) := rfl

/-- **`Hom(VX ∧_𝕊 F₀(K₊), Z) ≃ Hom(X ⊗ K, UZ)`.** -/
noncomputable def vTensorEquiv (X : Spectrum.{0}) (K : SSet.{0}) (Z : SymmetricSpectrum) :
    (forgetSeqLeft.obj X ⊗ Mk K ⟶ Z) ≃ (Spectrum.tensor X K ⟶ forgetSeq.obj Z) :=
  (tEq (Mk K) _ Z).symm.trans ((forgetSeqAdj.homEquiv X _).trans (levelEquiv X K Z))

/-- The coprojection `L_nX_n ⟶ VX`. -/
noncomputable def vι (X : Spectrum.{0}) (n : ℕ) : (Lfree n).obj (X.E n) ⟶ forgetSeqLeft.obj X :=
  Sigma.ι (fun n : ℕ => (Lfree n).obj (X.E n)) n ≫ coequalizer.π (vArrSigma X) (vArrShift X)

lemma forgetSeqAdj_homEquiv_f (X : Spectrum.{0}) (Y : SymmetricSpectrum)
    (φ : forgetSeqLeft.obj X ⟶ Y) (n : ℕ) :
    (forgetSeqAdj.homEquiv X Y φ).f n = (adjN n).homEquiv _ _ (vι X n ≫ φ) := by
  change (adjN n).homEquiv _ _ (Sigma.ι (fun n : ℕ => (Lfree n).obj (X.E n)) n ≫
    coequalizer.π (vArrSigma X) (vArrShift X) ≫ φ) = _
  exact congrArg ((adjN n).homEquiv _ _) (Category.assoc _ _ _).symm

/-- **The level formula**: level `n` of the bijection is the `L_n ⊣ U(-)_n`-adjunct of
`L_n(X_n ∧ K₊) ≅ L_nX_n ∧_𝕊 M ⟶ VX ∧_𝕊 M ⟶ Z`. -/
theorem vTensorEquiv_f (X : Spectrum.{0}) (K : SSet.{0}) (Z : SymmetricSpectrum)
    (g : forgetSeqLeft.obj X ⊗ Mk K ⟶ Z) (n : ℕ) :
    (vTensorEquiv X K Z g).f n =
      (adjN n).homEquiv _ _ ((kapX X n K).inv ≫ (vι X n ▷ Mk K) ≫ g) := by
  rw [vTensorEquiv, Equiv.trans_apply, Equiv.trans_apply, levelEquiv_f, forgetSeqAdj_homEquiv_f, tauE_apply, Equiv.symm_apply_apply, tEq_natural,
    Equiv.apply_symm_apply]

/-! ### Naturality -/

lemma spec_comp_f {X Y W : Spectrum.{0}} (a : X ⟶ Y) (b : Y ⟶ W) (n : ℕ) :
    (a ≫ b).f n = a.f n ≫ b.f n := rfl

/-- `K₊ ⟶ K'₊` in `PointedSSet`. -/
noncomputable abbrev plusPMap {K K' : SSet.{0}} (j : K ⟶ K') : plusP K ⟶ plusP K' :=
  PointedSSet.fromSimplicialPointed.map (PtSSet.plus.map j)

set_option maxHeartbeats 2000000 in
lemma kapX_inv_natural_right (X : Spectrum.{0}) (n : ℕ) {K K' : SSet.{0}} (j : K ⟶ K') :
    (kapX X n K).inv ≫ ((Lfree n).obj (X.E n) ◁ (freeSpectrum 0).map (plusPMap j)) =
      (Lfree n).map (PtSSet.smashMap (𝟙 _) (PtSSet.plus.map j)) ≫ (kapX X n K').inv :=
  iso_sq (kapX X n K) (kapX X n K') ((Lfree n).obj (X.E n) ◁ (freeSpectrum 0).map (plusPMap j))
    ((Lfree n).map (PtSSet.smashMap (𝟙 _) (PtSSet.plus.map j))) (kap_natural_right n (X.E n) j)

lemma kapX_inv_natural_left {X X' : Spectrum.{0}} (e : X' ⟶ X) (n : ℕ) (K : SSet.{0}) :
    (kapX X' n K).inv ≫ ((Lfree n).map (e.f n) ▷ Mk K) =
      (Lfree n).map (PtSSet.smashMap (e.f n) (𝟙 _)) ≫ (kapX X n K).inv :=
  iso_sq (kapX X' n K) (kapX X n K) ((Lfree n).map (e.f n) ▷ Mk K)
    ((Lfree n).map (PtSSet.smashMap (e.f n) (𝟙 _))) (kap_natural_left n (e.f n) K)

lemma natK_abs {C : Type*} [Category C] [MonoidalCategory C] {L V M M' A B Z : C}
    (ι : L ⟶ V) (w : M ⟶ M') (k₁ : A ⟶ L ⊗ M) (m : A ⟶ B) (k₂ : B ⟶ L ⊗ M')
    (h : k₁ ≫ L ◁ w = m ≫ k₂) (g : V ⊗ M' ⟶ Z) :
    k₁ ≫ (ι ▷ M) ≫ (V ◁ w) ≫ g = m ≫ k₂ ≫ (ι ▷ M') ≫ g := by
  rw [← whisker_exchange_assoc, reassoc_of% h]

lemma natX_abs {C : Type*} [Category C] [MonoidalCategory C] {L L' V V' M A B Z : C}
    (ι' : L' ⟶ V') (ι : L ⟶ V) (v : V' ⟶ V) (l : L' ⟶ L) (hv : ι' ≫ v = l ≫ ι)
    (k₁ : A ⟶ L' ⊗ M) (m : A ⟶ B) (k₂ : B ⟶ L ⊗ M) (h : k₁ ≫ l ▷ M = m ≫ k₂) (g : V ⊗ M ⟶ Z) :
    k₁ ≫ (ι' ▷ M) ≫ (v ▷ M) ≫ g = m ≫ k₂ ≫ (ι ▷ M) ≫ g := by
  rw [← comp_whiskerRight_assoc, hv, comp_whiskerRight_assoc, reassoc_of% h]

/-- **Naturality in the simplicial set.** -/
theorem vTensorEquiv_natK (X : Spectrum.{0}) {K K' : SSet.{0}} (j : K ⟶ K') (Z : SymmetricSpectrum)
    (g : forgetSeqLeft.obj X ⊗ Mk K' ⟶ Z) :
    vTensorEquiv X K Z ((forgetSeqLeft.obj X ◁ (freeSpectrum 0).map (plusPMap j)) ≫ g) =
      Spectrum.tensorMapRight X j ≫ vTensorEquiv X K' Z g := by
  refine Spectrum.hom_ext fun n => ?_
  rw [spec_comp_f, vTensorEquiv_f, vTensorEquiv_f, natK_abs _ _ _ _ _ (kapX_inv_natural_right X n j)]
  exact (adjN n).homEquiv_naturality_left _ _

lemma adjN_homEquiv_forgetSeq (n : ℕ) (A : PtSSet.{0}) {Z Z' : SymmetricSpectrum}
    (h : (Lfree n).obj A ⟶ Z) (ψ : Z ⟶ Z') :
    CategoryStruct.comp (Y := (forgetSeq.obj Z).E n) ((adjN n).homEquiv A Z h)
      ((forgetSeq.map ψ).f n) = (adjN n).homEquiv A Z' (h ≫ ψ) :=
  ((adjN n).homEquiv_naturality_right h ψ).symm

lemma comp_forgetSeq_E (n : ℕ) {A B : PtSSet.{0}} {Y : SymmetricSpectrum} (f : A ⟶ B)
    (g : B ⟶ (Rlev n).obj Y) :
    CategoryStruct.comp (Z := (forgetSeq.obj Y).E n) f g =
      CategoryStruct.comp (Z := (Rlev n).obj Y) f g := rfl

lemma vι_forgetSeqLeft_map {X X' : Spectrum.{0}} (e : X' ⟶ X) (n : ℕ) :
    vι X' n ≫ forgetSeqLeft.map e = (Lfree n).map (e.f n) ≫ vι X n := by
  apply ((adjN n).homEquiv _ _).injective
  have h1 : forgetSeqAdj.homEquiv X' _ (forgetSeqLeft.map e) =
      e ≫ forgetSeqAdj.homEquiv X _ (𝟙 _) := by
    rw [← Adjunction.homEquiv_naturality_left, Category.comp_id]
  have h2 := congrArg (fun φ => φ.f n) h1
  rw [forgetSeqAdj_homEquiv_f, spec_comp_f, forgetSeqAdj_homEquiv_f, Category.comp_id,
    comp_forgetSeq_E] at h2
  rw [h2, Adjunction.homEquiv_naturality_left]

/-- **Naturality in the sequential spectrum.** -/
theorem vTensorEquiv_natX {X X' : Spectrum.{0}} (e : X' ⟶ X) (K : SSet.{0}) (Z : SymmetricSpectrum)
    (g : forgetSeqLeft.obj X ⊗ Mk K ⟶ Z) :
    vTensorEquiv X' K Z ((forgetSeqLeft.map e ▷ Mk K) ≫ g) =
      Spectrum.tensorMapLeft e K ≫ vTensorEquiv X K Z g := by
  refine Spectrum.hom_ext fun n => ?_
  rw [spec_comp_f, vTensorEquiv_f, vTensorEquiv_f, natX_abs _ _ _ _ (vι_forgetSeqLeft_map e n) _ _ _
    (kapX_inv_natural_left e n K)]
  exact (adjN n).homEquiv_naturality_left _ _

end VEnr

end StableAdams.SectionedFibrationClassification.SymSp
