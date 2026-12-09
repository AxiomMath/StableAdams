module

public import StableAdams.AlgebraicTopology.Localization.StableHomotopyCategory.Basic
public import StableAdams.AlgebraicTopology.Spectra.Homology.ExternalProduct.Biadditive
public import StableAdams.AlgebraicTopology.Localization.SymmetricSpectra.LocalSphere
import Mathlib.CategoryTheory.EffectiveEpi.Comp
import Mathlib.CategoryTheory.ExtremalEpi
import StableAdams.AlgebraicTopology.Spectra.Symmetric.FilteredColimit.PLocalStableHomotopyGroup
import StableAdams.AlgebraicTopology.Spectra.Sequential.MayerVietoris.Colimit
import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableEquivalence.Cofiber.LevelFibrationComparison
import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableEquivalence.FibrantObjects
import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.Basic
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Compactness of the `p`-local sphere in the monoidal `p`-local homotopy category

* **`hUnitEquiv`**: `H(𝟙, [A]) ≃ π₀^{true}(A)` (`repM 0`, `Φ0`), natural in `A`;
* **`unitEquivP`**: `HP(𝟙, [QZ]_p) ≃ π₀(U L_p Z)` for every spectrum `Z`, natural in `Z`
  (`unitEquivP_natural`): the unit of `HP p` represents the derived `p`-local stable group `π₀^{(p)}`;
* **`unit_factor`**: for every small filtered diagram `D` of spectra and every colimit cocone `c`,
  every map `𝟙 ⟶ [Q c.pt]_p` of `HP p` factors through a stage `[Q D_k]_p`, via the filtered
  derived formula `isColimit_piSeq_Lc_colimit`.
-/

open CategoryTheory Limits MonoidalCategory MorphismProperty HomotopicalAlgebra

set_option backward.isDefEq.respectTransparency false

set_option linter.style.haveILetI false

attribute [-instance] CategoryTheory.catToReflQuiver

noncomputable section

namespace StableAdams.PLocalPicardGroup.InvertibleSpectra

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymStab StableAdams.ConnectiveComplexKTheory.SymStab StableAdams.ConnectiveComplexKTheory.ModStab
open StableAdams.SectionedFibrationClassification.SymSp StableAdams.AlgebraicPermutativeCategories.CoefProduct StableAdams.AlgebraicPermutativeCategories.CoefProduct.Ho StableAdams.MonoidalStableHomotopyCategory
open StableAdams.SmashingLocalization StableAdams.SymmetricMonoidalLocalization.CentralMonoidal StableAdams.SymmetricMonoidalLocalization.DerivedSymmetric
open StableAdams.SectionedFibrationClassification.CWedge

/-! ### Maps from the unit of `H` -/

/-- **`H(𝟙, [A]) ≃ π₀(A)`.** -/
def hUnitEquiv (A : CofSp) : (𝟙_ H ⟶ ob A) ≃ ((trueGroups 0).obj A.obj : Type) :=
  (repM 0 (ob A)).trans (Φ0 0 A).toEquiv

theorem hUnitEquiv_natural {A B : CofSp} (φ : 𝟙_ H ⟶ ob A) (f : A ⟶ B) :
    hUnitEquiv B (φ ≫ cofibrantToMonoidalHo.map f) = (trueGroups 0).map f.hom (hUnitEquiv A φ) := by
  exact (congrArg (Φ0 0 B) (repM_comp 0 φ (cofibrantToMonoidalHo.map f))).trans (Φ0_natural 0 f _)

variable (p : ℕ)

/-! ### Maps from the unit of `HP p` -/

/-- The unit of `HP p` is the image of the unit. -/
abbrev εP : 𝟙_ (HP p) ≅ obP p (𝟙_ CofSp) := Functor.Monoidal.εIso (obPF p)

/-- The unit of `H` is the image of the unit. -/
abbrev εH : 𝟙_ H ≅ ob (𝟙_ CofSp) := Functor.Monoidal.εIso cofibrantToMonoidalHo

/-- The map from `H(𝟙, [L])` to `HP(𝟙, [L]_p)`. -/
def toPU {A : CofSp} (φ : 𝟙_ H ⟶ ob A) : 𝟙_ (HP p) ⟶ obP p A := (εP p).hom ≫ toPHom p ((εH).inv ≫ φ)

theorem toPU_bijective {L : CofSp} (hL : (Jp p).rlp (terminal.from L.obj)) :
    Function.Bijective (toPU p : (𝟙_ H ⟶ ob L) → (𝟙_ (HP p) ⟶ obP p L)) := by
  have h1 : Function.Bijective (fun φ : 𝟙_ H ⟶ ob L => (εH).inv ≫ φ) :=
    ⟨fun a b h => by simpa using congrArg ((εH).hom ≫ ·) h, fun ψ => ⟨(εH).hom ≫ ψ, by simp⟩⟩
  have h2 : Function.Bijective (fun ψ : obP p (𝟙_ CofSp) ⟶ obP p L => (εP p).hom ≫ ψ) :=
    ⟨fun a b h => by simpa using congrArg ((εP p).inv ≫ ·) h, fun ψ => ⟨(εP p).inv ≫ ψ, by simp⟩⟩
  exact h2.comp ((toPHom_bijective p hL).comp h1)

theorem toPU_natural {A B : CofSp} (φ : 𝟙_ H ⟶ ob A) (f : A ⟶ B) :
    toPU p (φ ≫ cofibrantToMonoidalHo.map f) = toPU p φ ≫ (obPF p).map f := by
  unfold toPU
  rw [← Category.assoc, toPHom_comp, toPHom_map]
  simp only [Category.assoc]

/-! ### The comparison `π₀^{true}(Q L_p Z) ≅ π₀(U L_p Z)` -/

/-- The cofibrant replacement of a `J_p`-fibrant spectrum is `J_p`-fibrant. -/
theorem cofRep_local {W : SymmetricSpectrum} (hW : (Jp p).rlp (terminal.from W)) :
    (Jp p).rlp (terminal.from (cofRep.obj W)) := by
  have h : genI.rlp ≤ (Jp p).rlp := by
    rw [← rlp_genJp_inf_WJp_eq' p]; exact inf_le_left
  have e : terminal.from (cofRep.obj W) = cofRepπ.app W ≫ terminal.from W := terminal.hom_ext _ _
  rw [e]
  exact (Jp p).rlp.comp_mem _ _ (h _ (cofRepπ_rlp W)) hW

/-- The cofibrant replacement of a `J`-fibrant spectrum is `J`-fibrant. -/
theorem cofRep_J {W : SymmetricSpectrum} (hW : J.rlp (terminal.from W)) : J.rlp (terminal.from (cofRep.obj W)) := by
  have e : terminal.from (cofRep.obj W) = cofRepπ.app W ≫ terminal.from W := terminal.hom_ext _ _
  rw [e]
  have h : genI.rlp ≤ J.rlp := by rw [← rlp_genJ_inf_WOmega_eq']; exact inf_le_left
  exact J.rlp.comp_mem _ _ (h _ (cofRepπ_rlp W)) hW

theorem isIso_piSeq_omegaRepη_cofRep {W : SymmetricSpectrum} (hW : J.rlp (terminal.from W)) :
    IsIso ((piSeq 0).map (omegaRepη.app (cofRep.obj W))) :=
  isIso_piSeq_of_levelW (levelW_of_WOmega_of_rlp_terminal _ (omegaRepη_WOmega _) (cofRep_J hW) (omegaRep_rlp _)) 0

instance isIso_piSeq_cofRepπ (W : SymmetricSpectrum) : IsIso ((piSeq 0).map (cofRepπ.app W)) :=
  isIso_piSeq_of_levelW (levelW_of_rlp_genI (cofRepπ_rlp W)) 0

/-- `π₀^{true}(Q W) ≅ π₀(U W)` for `J`-fibrant `W`. -/
def tauIso {W : SymmetricSpectrum} (hW : J.rlp (terminal.from W)) :
    (piSeq 0).obj (omegaRep.obj (cofRep.obj W)) ≅ (piSeq 0).obj W :=
  haveI := isIso_piSeq_omegaRepη_cofRep hW
  (asIso ((piSeq 0).map (omegaRepη.app (cofRep.obj W)))).symm ≪≫ asIso ((piSeq 0).map (cofRepπ.app W))

theorem tauIso_natural {W W' : SymmetricSpectrum} (hW : J.rlp (terminal.from W)) (hW' : J.rlp (terminal.from W'))
    (h : W ⟶ W') :
    (piSeq 0).map (omegaRep.map (cofRep.map h)) ≫ (tauIso hW').hom = (tauIso hW).hom ≫ (piSeq 0).map h := by
  haveI := isIso_piSeq_omegaRepη_cofRep hW
  haveI := isIso_piSeq_omegaRepη_cofRep hW'
  have e1 : cofRep.map h ≫ omegaRepη.app (cofRep.obj W') = omegaRepη.app (cofRep.obj W) ≫ omegaRep.map (cofRep.map h) :=
    omegaRepη.naturality (cofRep.map h)
  have e2 : cofRep.map h ≫ cofRepπ.app W' = cofRepπ.app W ≫ h := cofRepπ.naturality h
  rw [← cancel_epi ((piSeq 0).map (omegaRepη.app (cofRep.obj W)))]
  simp only [tauIso, Iso.trans_hom, Iso.symm_hom, asIso_hom, asIso_inv]
  rw [← Functor.map_comp_assoc, ← e1, Functor.map_comp_assoc, IsIso.hom_inv_id_assoc, ← Functor.map_comp, e2,
    Functor.map_comp]
  simp only [Category.assoc, IsIso.hom_inv_id_assoc]

/-- The cofibrant `J_p`-fibrant replacement of the central reflection. -/
abbrev KL (Z : SymmetricSpectrum) : CofSp := QcF.obj (StableAdams.SmashingLocalization.Lc p Z)

theorem KL_local (Z : SymmetricSpectrum) : (Jp p).rlp (terminal.from (KL p Z).obj) :=
  cofRep_local p (Lc_local p Z)

theorem Lc_J (Z : SymmetricSpectrum) : J.rlp (terminal.from (StableAdams.SmashingLocalization.Lc p Z)) :=
  MorphismProperty.antitone_rlp (J_le_Jp' p) _ (Lc_local p Z)

/-- The replaced central unit `[QZ] ⟶ [Q L_p Z]`. -/
abbrev etaQ (Z : SymmetricSpectrum) : QcF.obj Z ⟶ KL p Z := QcF.map (centralUnit p Z)

theorem QcF_isIso {Z Z' : SymmetricSpectrum} (f : Z ⟶ Z') (hf : WJp p f) : IsIso ((obPF p).map (QcF.map f)) :=
  obPF_inverts p (QcF.map f) (QcF_rel (WJp p) f hf)

instance etaQ_isIso (Z : SymmetricSpectrum) : IsIso ((obPF p).map (etaQ p Z)) := QcF_isIso p _ (centralUnit_WJp p Z)

/-- `toPU` as an equivalence. -/
def toPUEquiv {L : CofSp} (hL : (Jp p).rlp (terminal.from L.obj)) : (𝟙_ H ⟶ ob L) ≃ (𝟙_ (HP p) ⟶ obP p L) :=
  Equiv.ofBijective _ (toPU_bijective p hL)

theorem toPUEquiv_symm_natural {A B : CofSp} (hA : (Jp p).rlp (terminal.from A.obj))
    (hB : (Jp p).rlp (terminal.from B.obj)) (v : 𝟙_ (HP p) ⟶ obP p A) (f : A ⟶ B) :
    (toPUEquiv p hB).symm (v ≫ (obPF p).map f) = (toPUEquiv p hA).symm v ≫ cofibrantToMonoidalHo.map f := by
  rw [Equiv.symm_apply_eq]
  change v ≫ (obPF p).map f = toPU p (_ ≫ _)
  rw [toPU_natural]
  congr 1
  exact ((toPUEquiv p hA).apply_symm_apply v).symm

/-- **`HP(𝟙, [QZ]_p) ≃ π₀(U L_p Z)`**: the unit of `HP p` represents the derived `p`-local `π₀`. -/
def unitEquivP (Z : SymmetricSpectrum) :
    (𝟙_ (HP p) ⟶ obP p (QcF.obj Z)) ≃ ((piSeq 0).obj (StableAdams.SmashingLocalization.Lc p Z) : Type) :=
  ((Iso.refl _).homCongr (asIso ((obPF p).map (etaQ p Z)))).trans
    (((toPUEquiv p (KL_local p Z)).symm.trans (hUnitEquiv (KL p Z))).trans
      (tauIso (Lc_J p Z)).addCommGroupIsoToAddEquiv.toEquiv)

theorem unitEquivP_apply (Z : SymmetricSpectrum) (u : 𝟙_ (HP p) ⟶ obP p (QcF.obj Z)) :
    unitEquivP p Z u = (tauIso (Lc_J p Z)).hom
      (hUnitEquiv (KL p Z) ((toPUEquiv p (KL_local p Z)).symm (u ≫ (obPF p).map (etaQ p Z)))) := by
  simp [unitEquivP]
  rfl

/-- **Naturality of `unitEquivP`.** -/
theorem unitEquivP_natural {Z Z' : SymmetricSpectrum} (g : Z ⟶ Z') (u : 𝟙_ (HP p) ⟶ obP p (QcF.obj Z)) :
    unitEquivP p Z' (u ≫ (obPF p).map (QcF.map g)) = (piSeq 0).map ((LcFun p).map g) (unitEquivP p Z u) := by
  have hsq : QcF.map g ≫ etaQ p Z' = etaQ p Z ≫ QcF.map ((LcFun p).map g) := by
    rw [← QcF.map_comp, ← QcF.map_comp]
    congr 1
    exact (centralUnitN p).naturality g
  rw [unitEquivP_apply, unitEquivP_apply, Category.assoc, ← Functor.map_comp, hsq, Functor.map_comp,
    ← Category.assoc, toPUEquiv_symm_natural p (KL_local p Z) (KL_local p Z'), hUnitEquiv_natural]
  have t := ConcreteCategory.congr_hom (tauIso_natural (Lc_J p Z) (Lc_J p Z') ((LcFun p).map g))
    (hUnitEquiv (KL p Z) ((toPUEquiv p (KL_local p Z)).symm (u ≫ (obPF p).map (etaQ p Z))))
  rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at t
  exact t

/-- `π₀(U L_p -)` preserves small filtered colimits. -/
instance preservesColimit_piSeq_Lc {K : Type} [SmallCategory K] [IsFiltered K] (D : K ⥤ SymmetricSpectrum) :
    PreservesColimit D (LcFun p ⋙ piSeq 0) :=
  preservesColimit_of_preserves_colimit_cocone (colimit.isColimit D)
    (StableAdams.PLocalPicardGroup.FilteredStable.isColimit_piSeq_Lc_colimit p D 0)

/-- **The `p`-local sphere is compact: maps out of it factor through a finite stage of a filtered colimit.** -/
theorem unit_factor {K : Type} [SmallCategory K] [IsFiltered K] {D : K ⥤ SymmetricSpectrum} {c : Cocone D}
    (hc : IsColimit c) (u : 𝟙_ (HP p) ⟶ obP p (QcF.obj c.pt)) :
    ∃ (k : K) (v : 𝟙_ (HP p) ⟶ obP p (QcF.obj (D.obj k))), v ≫ (obPF p).map (QcF.map (c.ι.app k)) = u := by
  have hc' := isColimitOfPreserves (LcFun p ⋙ piSeq 0) hc
  obtain ⟨k, y, hy⟩ := Concrete.isColimit_exists_rep (D ⋙ LcFun p ⋙ piSeq 0) hc' (unitEquivP p c.pt u)
  refine ⟨k, (unitEquivP p (D.obj k)).symm y, (unitEquivP p c.pt).injective ?_⟩
  rw [unitEquivP_natural, Equiv.apply_symm_apply]
  exact hy

end StableAdams.PLocalPicardGroup.InvertibleSpectra
