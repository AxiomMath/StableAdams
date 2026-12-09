module

public import StableAdams.AlgebraicTopology.Spectra.FiniteCell.CellComplex
public import StableAdams.AlgebraicTopology.Spectra.FiniteCell.SphereHomology
public import StableAdams.AlgebraicTopology.Localization.StableHomotopyCategory.Basic
public import Mathlib.Algebra.Category.Grp.Zero
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import StableAdams.AlgebraicTopology.Spectra.Homology.LongExactSequence.EilenbergMacLaneCoefficients
public import StableAdams.AlgebraicTopology.Spectra.FiniteCell.HomologyBoundaryAdditive
public import StableAdams.AlgebraicTopology.Localization.StableHomotopyCategory.SphereCompact
public import StableAdams.AlgebraicTopology.Picard.InvertibleSpectra.CompactRetract
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Coefficient homology of finite cell spectra and of invertible `p`-local spectra

For a `p`-local coefficient ring `A` (`R = ℤ_(p)`, `k = 𝔽_p`, `p = 2` included):

* **`locCellCx_homology_fg`** (Noetherian `A`): the homology of a finite cell spectrum in
  cofiber-sequence form is finitely generated in every degree;
  the proof is the actual exact sequence `H(QE) ⟶ H(QE') ⟶ H(C(Qj))` (`Spec.les_exact_target`) with the
  sphere homology of the cells;
* **`IsLocCellRetract p X`**: `X` is a retract of a finite cell spectrum `E` in the `p`-local category, presented in
  `H` as maps `[QX] ⟶ [Q L_p E] ⟶ [Q L_p X]` composing to the actual central unit;
  `locCellRetract_homology_fg`;
* **`invertible_isLocCellRetract`**: if `X ∧ Y ≃ S` in the `p`-local homotopy category, both `X` and `Y` are
  `p`-local retracts of actual finite cell spectra (the finite stages of the actual filtered cell presentation), so
  `H_*(X; A)` and `H_*(Y; A)` are finitely generated in every degree (**`invertible_homology_fg`**).
-/

open CategoryTheory Limits MonoidalCategory MorphismProperty HomotopicalAlgebra
open scoped ZeroObject

set_option backward.isDefEq.respectTransparency false

set_option linter.style.haveILetI false

attribute [-instance] CategoryTheory.catToReflQuiver

noncomputable section

namespace StableAdams.PLocalPicardGroup.InvertibleSpectra

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymStab StableAdams.ConnectiveComplexKTheory.SymStab StableAdams.SectionedFibrationClassification.SymSp
open StableAdams.AlgebraicPermutativeCategories.CoefProduct StableAdams.AlgebraicPermutativeCategories.CoefProduct.Ho StableAdams.AlgebraicPermutativeCategories.CoefProduct.CofBdry StableAdams.MonoidalStableHomotopyCategory
open StableAdams.IntervalObjectMappingCone StableAdams.SymmetricMonoidalLocalization.CentralMonoidal StableAdams.SymmetricMonoidalLocalization.DerivedSymmetric
open StableAdams.SmashingLocalization StableAdams.FiniteCellSpectra

variable (A : Type) [CommRing A]

/-! ### Homology along isomorphisms of `H` -/

theorem hH_id (K : SymmetricSpectrum) [MonObj K] (n : ℤ) {X : SymmetricSpectrum} (x : Hom.hom K n X) :
    hH K n (𝟙 (ob (Hom.Kq X))) x = x := by
  unfold hH
  rw [MonoidalCategory.whiskerLeft_id, pmap_id, AddEquiv.symm_apply_apply]

/-- An isomorphism `[QX] ≅ [QY]` of `H` induces an `A`-linear isomorphism of homology. -/
def hIsoLin (i : ℤ) {X Y : SymmetricSpectrum} (e : ob (Hom.Kq X) ≅ ob (Hom.Kq Y)) :
    Spec.H A i X ≃ₗ[A] Spec.H A i Y :=
  LinearEquiv.ofLinearMap (hHA A i e.hom) (hHA A i e.inv)
    (by ext y; simp only [LinearMap.coe_comp, Function.comp_apply, hHA_apply, LinearMap.id_coe, id_eq]
        rw [hH_comp, e.inv_hom_id, hH_id])
    (by ext y; simp only [LinearMap.coe_comp, Function.comp_apply, hHA_apply, LinearMap.id_coe, id_eq]
        rw [hH_comp, e.hom_inv_id, hH_id])

/-- The homology of a zero spectrum vanishes. -/
theorem zero_homology_subsingleton (i : ℤ) {E : SymmetricSpectrum} (hE : IsZero E) :
    Subsingleton (Spec.H A i E) := by
  have hc : genI.rlp.llp (initial.to E) := by
    haveI : IsIso (initial.to E) := isIso_of_isInitial initialIsInitial hE.isInitial _
    exact MorphismProperty.llp_of_isIso _ _
  have hw : WOmega (0 : E ⟶ (0 : SymmetricSpectrum)) := by
    haveI : IsIso (0 : E ⟶ (0 : SymmetricSpectrum)) := ⟨⟨0, hE.eq_of_src _ _, (isZero_zero _).eq_of_src _ _⟩⟩
    exact MorphismProperty.of_isIso WOmega _
  have h := CofBdry.hom_isZero_of_weak (Spec.HA A) i hc hw
  exact (AddCommGrpCat.isZero_iff_subsingleton.1 h)

/-- Homology of a cell spectrum: `[QZ] ≅ S q` gives `H_i(Z; A) ≃ₗ[A] H_i(sph q; A)`. -/
def cellHomLin (i q : ℤ) {Z : SymmetricSpectrum} (e : ob (Hom.Kq Z) ≅ hoD.S q) :
    Spec.H A i Z ≃ₗ[A] Spec.H A i (sph q) :=
  hIsoLin A i (e ≪≫ (qsphIso q).symm)

theorem cell_homology_fg (i q : ℤ) {Z : SymmetricSpectrum} (e : ob (Hom.Kq Z) ≅ hoD.S q) :
    Module.Finite A (Spec.H A i Z) := by
  have := sph_homology_fg A q i
  exact Module.Finite.equiv (cellHomLin A i q e).symm

/-- `H(QE) ≃ₗ H(E)`. -/
def qHLin (i : ℤ) (E : SymmetricSpectrum) : Spec.H A i (cofRep.obj E) ≃ₗ[A] Spec.H A i E :=
  LinearEquiv.ofBijective (Spec.hmapA A i (cofRepπ.app E))
    (hmapAdd_bijective_of_WOmega (Spec.HA A) i _ (q_WOmega E))

/-! ### Finite generation for finite cell spectra -/

variable {p : ℕ}

theorem locCellCx_homology_fg [IsNoetherianRing A] (hA : PLocalCoef p A) {E : SymmetricSpectrum}
    (h : IsLocCellCx p E) (i : ℤ) : Module.Finite A (Spec.H A i E) := by
  induction h generalizing i with
  | @zero E hE =>
    have := zero_homology_subsingleton A i hE
    have : Finite (Spec.H A i E) := Finite.of_subsingleton
    exact Module.Finite.of_finite
  | @cell E E' j q he _ ih =>
    obtain ⟨e⟩ := he
    have hE := ih i
    have hQE : Module.Finite A (Spec.H A i (cofRep.obj E)) := Module.Finite.equiv (qHLin A i E).symm
    have hC := cell_homology_fg A i q e
    let f := Spec.hmapA A i (cofRep.map j)
    let g := Spec.hmapA A i (incl j)
    have hker : LinearMap.ker g = LinearMap.range f := by
      ext y
      exact Spec.les_exact_target A i j y
    have hQE' : Module.Finite A (Spec.H A i (cofRep.obj E')) := by
      refine ⟨Submodule.fg_of_fg_map_of_fg_inf_ker g (s := ⊤) ?_ ?_⟩
      · exact IsNoetherian.noetherian _
      · rw [top_inf_eq, hker, LinearMap.range_eq_map]
        exact Module.Finite.fg_top.map f
    exact Module.Finite.equiv (qHLin A i E')
  | @weq E E' w hw _ ih =>
    have := ih i
    exact Module.Finite.equiv (LinearEquiv.ofBijective (Spec.hmapA A i w) (hmapA_bijective_of_WJp hA i w hw))
  | @weqInv E E' w hw _ ih =>
    have := ih i
    exact Module.Finite.equiv (LinearEquiv.ofBijective (Spec.hmapA A i w) (hmapA_bijective_of_WJp hA i w hw)).symm

/-! ### Retracts in the `p`-local category -/

variable (p)

/-- **Retracts of finite cell spectra in the `p`-local category**, presented in `H`. -/
def IsLocCellRetract (X : SymmetricSpectrum) : Prop :=
  ∃ E : SymmetricSpectrum, IsLocCellCx p E ∧
    ∃ (i : ob (Hom.Kq X) ⟶ ob (Hom.Kq (Lc p E))) (r : ob (Hom.Kq (Lc p E)) ⟶ ob (Hom.Kq (Lc p X))),
      i ≫ r = locUnitH p X

variable {p}

theorem locCellRetract_homology_fg [IsNoetherianRing A] (hA : PLocalCoef p A) {X : SymmetricSpectrum}
    (h : IsLocCellRetract p X) (n : ℤ) : Module.Finite A (Spec.H A n X) := by
  obtain ⟨E, hE, i, r, hir⟩ := h
  have := locCellCx_homology_fg A hA hE n
  have hL : Module.Finite A (Spec.H A n (Lc p E)) :=
    Module.Finite.equiv (LinearEquiv.ofBijective (Spec.hmapA A n (centralUnit p E))
      (hmapA_bijective_of_WJp hA n _ (centralUnit_WJp p E)))
  exact Module.Finite.of_injective (hHA A n i) (locRetract_hom_injective A hA i r hir n)

/-! ### From retracts in `HP p` to retracts presented in `H` -/

variable (p)

theorem qmap_eq_QcF {Z Z' : SymmetricSpectrum} (f : Z ⟶ Z') : Hom.qmap f = QcF.map f := rfl

/-- **A retract in the `p`-local homotopy category `HP p` is a retract presented in `H`.** -/
theorem retract_HP_to_H {X F : SymmetricSpectrum} (s : obP p (QcF.obj X) ⟶ obP p (QcF.obj F))
    (r : obP p (QcF.obj F) ⟶ obP p (QcF.obj X)) (h : s ≫ r = 𝟙 _) :
    ∃ (i : ob (Hom.Kq X) ⟶ ob (Hom.Kq (Lc p F))) (r' : ob (Hom.Kq (Lc p F)) ⟶ ob (Hom.Kq (Lc p X))),
      i ≫ r' = locUnitH p X := by
  obtain ⟨i, hi⟩ := (toPHom_bijective p (A := QcF.obj X) (KL_local p F)).2 (s ≫ (obPF p).map (etaQ p F))
  obtain ⟨r', hr'⟩ := (toPHom_bijective p (A := KL p F) (KL_local p X)).2
    (inv ((obPF p).map (etaQ p F)) ≫ r ≫ (obPF p).map (etaQ p X))
  refine ⟨i, r', (toPHom_bijective p (A := QcF.obj X) (KL_local p X)).1 ?_⟩
  rw [toPHom_comp, hi, hr', locUnitH, qmap_eq_QcF, toPHom_map]
  simp only [Category.assoc, IsIso.hom_inv_id_assoc]
  rw [← Category.assoc, h, Category.id_comp]

/-- **Both an invertible `p`-local spectrum and its inverse are `p`-local retracts of actual finite cell
spectra.** -/
theorem invertible_isLocCellRetract {X Y : SymmetricSpectrum}
    (e : obP p (QcF.obj X) ⊗ obP p (QcF.obj Y) ≅ 𝟙_ (HP p)) : IsLocCellRetract p X ∧ IsLocCellRetract p Y := by
  obtain ⟨⟨F, ⟨sF⟩, s, r, h⟩, ⟨F', ⟨sF'⟩, s', r', h'⟩⟩ := invertible_compact_retract_both p e
  exact ⟨⟨F, FiniteStage.isLocCellCx p sF, retract_HP_to_H p s r h⟩,
    ⟨F', FiniteStage.isLocCellCx p sF', retract_HP_to_H p s' r' h'⟩⟩

variable {p}

/-- **The coefficient homology of an invertible `p`-local spectrum and of its inverse is finitely generated.** -/
theorem invertible_homology_fg [IsNoetherianRing A] (hA : PLocalCoef p A) {X Y : SymmetricSpectrum}
    (e : obP p (QcF.obj X) ⊗ obP p (QcF.obj Y) ≅ 𝟙_ (HP p)) (n : ℤ) :
    Module.Finite A (Spec.H A n X) ∧ Module.Finite A (Spec.H A n Y) :=
  ⟨locCellRetract_homology_fg A hA (invertible_isLocCellRetract p e).1 n,
    locCellRetract_homology_fg A hA (invertible_isLocCellRetract p e).2 n⟩

/-- **The case `R = ℤ_(p)`.** -/
theorem invertible_homology_fg_R (p : ℕ) [Fact p.Prime] {X Y : SymmetricSpectrum}
    (e : obP p (QcF.obj X) ⊗ obP p (QcF.obj Y) ≅ 𝟙_ (HP p)) (n : ℤ) :
    Module.Finite (StableAdams.ArithmeticFractureSquare.PLocal.R p) (Spec.H (StableAdams.ArithmeticFractureSquare.PLocal.R p) n X) ∧
      Module.Finite (StableAdams.ArithmeticFractureSquare.PLocal.R p) (Spec.H (StableAdams.ArithmeticFractureSquare.PLocal.R p) n Y) :=
  invertible_homology_fg _ (plocal_R p) e n

end StableAdams.PLocalPicardGroup.InvertibleSpectra
