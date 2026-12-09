module

public import StableAdams.AlgebraicTopology.Localization.StableHomotopyCategory.Basic
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.FiniteCell.Replacement
import StableAdams.AlgebraicTopology.Localization.StableHomotopyCategory.SphereCompact
import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.Monoidal.Flat
import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableEquivalence.Cofiber.LevelFibrationComparison
import StableAdams.AlgebraicTopology.Localization.SymmetricSpectra.LocalEquivalenceOfFibrant
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Invertible `p`-local spectra are compact, and retracts of finite cell spectra

Let `X ∧ Y ≃ S` in the monoidal `p`-local homotopy category `HP p` (derived smash of the cofibrant replacements,
`e : [QX]_p ⊗ [QY]_p ≅ 𝟙`).

* `phiIso T Z : [T]_p ⊗ [QZ]_p ≅ [Q(T ∧ Z)]_p` (cofibrant `T`), natural in `Z` (`phiIso_natural`);
* **`invertible_factor`**: `X` is compact for filtered (homotopy) colimits in the
  `p`-local homotopy category: for every small filtered diagram `D` of spectra with colimit cocone `c`, every map
  `[QX]_p ⟶ [Q c.pt]_p` factors through a stage. The proof smashes
  with the inverse `Y` (`thetaMap`, `xiMap`) and uses the compactness of the `p`-local sphere (`unit_factor`) and the
  preservation of colimits by the actual smash;
* **`invertible_finiteStage_retract`**: `[QX]_p` is a retract of `[QF]_p` for an actual finite cell spectrum `F`
  (`StableAdams.FiniteCellSpectra.FiniteStage`: finitely many attachments along the generating cofibrations
  `F_n(∂Δ^m₊) ⟶ F_n(Δ^m₊)`), a finite stage of the actual filtered cell presentation `Replacement.presentation X`;
* **`invertible_compact_retract_both`**: the same for `X` and for its inverse `Y`.
-/

open CategoryTheory Limits MonoidalCategory MorphismProperty HomotopicalAlgebra

set_option backward.isDefEq.respectTransparency false

attribute [-instance] CategoryTheory.catToReflQuiver

noncomputable section

namespace StableAdams.PLocalPicardGroup.InvertibleSpectra

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymStab StableAdams.ConnectiveComplexKTheory.SymStab StableAdams.ConnectiveComplexKTheory.ModStab
open StableAdams.SectionedFibrationClassification.SymSp StableAdams.AlgebraicPermutativeCategories.CoefProduct StableAdams.AlgebraicPermutativeCategories.CoefProduct.Ho StableAdams.MonoidalStableHomotopyCategory
open StableAdams.SmashingLocalization StableAdams.SymmetricMonoidalLocalization.CentralMonoidal StableAdams.SymmetricMonoidalLocalization.DerivedSymmetric
open StableAdams.FiniteCellSpectra

variable (p : ℕ)

/-! ### Smashing with a cofibrant spectrum -/

section Phi

variable (T : CofSp)

/-- `T ∧ Q Z ⟶ T ∧ Z` is a stable equivalence. -/
theorem whiskerQ_W (Z : SymmetricSpectrum) : WJp p (T.obj ◁ cofRepπ.app Z) :=
  WOmega_le_WJp p _ (whiskerLeft_WOmega_of_cof' T.property _ (q_WOmega Z))

/-- The cofibrant spectrum `T ∧ Q Z`. -/
abbrev TQ (Z : SymmetricSpectrum) : CofSp := T ⊗ QcF.obj Z

instance qCofTQ_isIso (Z : SymmetricSpectrum) : IsIso ((obPF p).map (qCof.app (TQ T Z))) :=
  obPF_inverts p _ (qCof_mem_general (WJp p) _)

instance whiskerQ_isIso (Z : SymmetricSpectrum) : IsIso ((obPF p).map (QcF.map (T.obj ◁ cofRepπ.app Z))) :=
  QcF_isIso p _ (whiskerQ_W p T Z)

/-- **`[T]_p ⊗ [QZ]_p ≅ [Q(T ∧ Z)]_p`.** -/
def phiIso (Z : SymmetricSpectrum) : obP p T ⊗ obP p (QcF.obj Z) ≅ obP p (QcF.obj (T.obj ⊗ Z)) :=
  Functor.Monoidal.μIso (obPF p) T (QcF.obj Z) ≪≫ (asIso ((obPF p).map (qCof.app (TQ T Z)))).symm ≪≫
    asIso ((obPF p).map (QcF.map (T.obj ◁ cofRepπ.app Z)))

theorem phiIso_natural {Z Z' : SymmetricSpectrum} (g : Z ⟶ Z') :
    (phiIso p T Z).hom ≫ (obPF p).map (QcF.map (T.obj ◁ g)) =
      obP p T ◁ (obPF p).map (QcF.map g) ≫ (phiIso p T Z').hom := by
  have hμ := Functor.LaxMonoidal.μ_natural_right (obPF p) T (QcF.map g)
  have hq : (ObjectProperty.ι IsCof ⋙ QcF).map (T ◁ QcF.map g) ≫ qCof.app (TQ T Z') =
      qCof.app (TQ T Z) ≫ (T ◁ QcF.map g) := qCof.naturality _
  have hπ : (T.obj ◁ cofRep.map g) ≫ (T.obj ◁ cofRepπ.app Z') = (T.obj ◁ cofRepπ.app Z) ≫ (T.obj ◁ g) := by
    rw [← MonoidalCategory.whiskerLeft_comp, ← MonoidalCategory.whiskerLeft_comp, cofRepπ.naturality]; rfl
  have hq' : (obPF p).map (T ◁ QcF.map g) ≫ inv ((obPF p).map (qCof.app (TQ T Z'))) =
      inv ((obPF p).map (qCof.app (TQ T Z))) ≫ (obPF p).map (QcF.map (T.obj ◁ cofRep.map g)) := by
    rw [IsIso.comp_inv_eq, Category.assoc, IsIso.eq_inv_comp, ← Functor.map_comp, ← Functor.map_comp]
    exact congrArg (obPF p).map hq.symm
  have hπ' : (obPF p).map (QcF.map (T.obj ◁ cofRep.map g)) ≫ (obPF p).map (QcF.map (T.obj ◁ cofRepπ.app Z')) =
      (obPF p).map (QcF.map (T.obj ◁ cofRepπ.app Z)) ≫ (obPF p).map (QcF.map (T.obj ◁ g)) := by
    rw [← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp, hπ]
  simp only [phiIso, Iso.trans_hom, Iso.symm_hom, asIso_hom, asIso_inv, Functor.Monoidal.μIso_hom, Category.assoc]
  rw [reassoc_of% hμ, reassoc_of% hq', hπ']

end Phi

/-! ### Compactness of invertible spectra -/

section Invertible

variable {X Y : SymmetricSpectrum} (e : obP p (QcF.obj X) ⊗ obP p (QcF.obj Y) ≅ 𝟙_ (HP p))

/-- `[QY]_p ⊗ [QX]_p ≅ 𝟙`. -/
abbrev eT : obP p (QcF.obj Y) ⊗ obP p (QcF.obj X) ≅ 𝟙_ (HP p) := β_ _ _ ≪≫ e

/-- From maps `X ⟶ Z` to maps `𝟙 ⟶ Y ⊗ Z`. -/
def thetaMap {Z : HP p} (φ : obP p (QcF.obj X) ⟶ Z) : 𝟙_ (HP p) ⟶ obP p (QcF.obj Y) ⊗ Z :=
  (eT p e).inv ≫ obP p (QcF.obj Y) ◁ φ

/-- From maps `𝟙 ⟶ Y ⊗ Z` to maps `X ⟶ Z`. -/
def xiMap {Z : HP p} (ψ : 𝟙_ (HP p) ⟶ obP p (QcF.obj Y) ⊗ Z) : obP p (QcF.obj X) ⟶ Z :=
  (ρ_ _).inv ≫ obP p (QcF.obj X) ◁ ψ ≫ (α_ _ _ _).inv ≫ e.hom ▷ Z ≫ (λ_ Z).hom

theorem xiMap_natural {Z Z' : HP p} (ψ : 𝟙_ (HP p) ⟶ obP p (QcF.obj Y) ⊗ Z) (g : Z ⟶ Z') :
    xiMap p e (ψ ≫ obP p (QcF.obj Y) ◁ g) = xiMap p e ψ ≫ g := by
  unfold xiMap
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc, leftUnitor_naturality]

/-- The automorphism `θ` of `[QX]_p`. -/
def thetaIso : obP p (QcF.obj X) ≅ obP p (QcF.obj X) :=
  (ρ_ _).symm ≪≫ whiskerLeftIso _ (eT p e).symm ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso e _ ≪≫ λ_ _

theorem xi_theta {Z : HP p} (φ : obP p (QcF.obj X) ⟶ Z) : xiMap p e (thetaMap p e φ) = (thetaIso p e).hom ≫ φ := by
  have h : thetaMap p e φ = (eT p e).inv ≫ obP p (QcF.obj Y) ◁ φ := rfl
  rw [h, xiMap_natural]
  simp [xiMap, thetaIso]

include e in
/-- **Invertible spectra are compact: maps into a filtered colimit factor through a stage.** -/
theorem invertible_factor {K : Type} [SmallCategory K] [IsFiltered K] {D : K ⥤ SymmetricSpectrum} {c : Cocone D}
    (hc : IsColimit c) (φ : obP p (QcF.obj X) ⟶ obP p (QcF.obj c.pt)) :
    ∃ (k : K) (φk : obP p (QcF.obj X) ⟶ obP p (QcF.obj (D.obj k))),
      φk ≫ (obPF p).map (QcF.map (c.ι.app k)) = φ := by
  let T := QcF.obj Y
  have hc' : IsColimit ((tensorLeft T.obj).mapCocone c) := isColimitOfPreserves (tensorLeft T.obj) hc
  obtain ⟨k, v, hv⟩ := unit_factor p hc' (thetaMap p e φ ≫ (phiIso p T c.pt).hom)
  refine ⟨k, (thetaIso p e).inv ≫ xiMap p e (v ≫ (phiIso p T (D.obj k)).inv), ?_⟩
  have h1 : (v ≫ (phiIso p T (D.obj k)).inv) ≫ obP p T ◁ (obPF p).map (QcF.map (c.ι.app k)) =
      thetaMap p e φ := by
    have hn : (phiIso p T (D.obj k)).hom ≫ (obPF p).map (QcF.map (T.obj ◁ c.ι.app k)) =
        obP p T ◁ (obPF p).map (QcF.map (c.ι.app k)) ≫ (phiIso p T c.pt).hom := phiIso_natural p T (c.ι.app k)
    have hn' : (phiIso p T (D.obj k)).inv ≫ obP p T ◁ (obPF p).map (QcF.map (c.ι.app k)) =
        (obPF p).map (QcF.map (T.obj ◁ c.ι.app k)) ≫ (phiIso p T c.pt).inv := by
      rw [Iso.inv_comp_eq, ← Category.assoc, hn, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    rw [Category.assoc, hn', ← Category.assoc]
    change (v ≫ (obPF p).map (QcF.map (((tensorLeft T.obj).mapCocone c).ι.app k))) ≫ _ = _
    rw [hv, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rw [Category.assoc, ← xiMap_natural, h1, xi_theta, Iso.inv_hom_id_assoc]

end Invertible

/-! ### Retraction onto a finite stage of the actual cell presentation -/

instance projection_isIso (X : SymmetricSpectrum) : IsIso ((obPF p).map (QcF.map (Replacement.projection X))) :=
  QcF_isIso p _ (levelW_le_WJp p _ (levelW_of_rlp_genI (Replacement.rlp X)))

/-- **An invertible `p`-local spectrum is a retract, in the `p`-local homotopy category, of an actual finite cell
spectrum**, namely of a finite stage of the actual filtered cell presentation of `X`. -/
theorem invertible_finiteStage_retract {X Y : SymmetricSpectrum}
    (e : obP p (QcF.obj X) ⊗ obP p (QcF.obj Y) ≅ 𝟙_ (HP p)) :
    ∃ (F : SymmetricSpectrum) (_ : Nonempty (FiniteStage F)) (s : obP p (QcF.obj X) ⟶ obP p (QcF.obj F))
      (r : obP p (QcF.obj F) ⟶ obP p (QcF.obj X)), s ≫ r = 𝟙 _ := by
  let P := Replacement.presentation X
  let a := asIso ((obPF p).map (QcF.map (Replacement.projection X)))
  obtain ⟨k, φk, hk⟩ := invertible_factor p e P.isColimit a.inv
  exact ⟨P.diagram.obj k, P.finite k, φk, (obPF p).map (QcF.map (P.incl.app k)) ≫ a.hom, by
    rw [← Category.assoc]
    change (φk ≫ (obPF p).map (QcF.map ((Cocone.mk _ P.incl).ι.app k))) ≫ a.hom = 𝟙 _
    rw [hk, Iso.inv_hom_id]⟩

/-- **Both an invertible spectrum and its inverse are compact and finite-stage retracts.** -/
theorem invertible_compact_retract_both {X Y : SymmetricSpectrum}
    (e : obP p (QcF.obj X) ⊗ obP p (QcF.obj Y) ≅ 𝟙_ (HP p)) :
    (∃ (F : SymmetricSpectrum) (_ : Nonempty (FiniteStage F)) (s : obP p (QcF.obj X) ⟶ obP p (QcF.obj F))
      (r : obP p (QcF.obj F) ⟶ obP p (QcF.obj X)), s ≫ r = 𝟙 _) ∧
    (∃ (F : SymmetricSpectrum) (_ : Nonempty (FiniteStage F)) (s : obP p (QcF.obj Y) ⟶ obP p (QcF.obj F))
      (r : obP p (QcF.obj F) ⟶ obP p (QcF.obj Y)), s ≫ r = 𝟙 _) :=
  ⟨invertible_finiteStage_retract p e, invertible_finiteStage_retract p (β_ _ _ ≪≫ e)⟩

end StableAdams.PLocalPicardGroup.InvertibleSpectra
