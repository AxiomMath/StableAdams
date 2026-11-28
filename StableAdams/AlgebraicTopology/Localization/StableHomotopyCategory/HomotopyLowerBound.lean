module

public import StableAdams.AlgebraicTopology.Spectra.FiniteCell.CellComplexHomology
public import StableAdams.AlgebraicTopology.Localization.SymmetricSpectra.LocalSphere
import Mathlib.Algebra.Category.Grp.Zero
import StableAdams.AlgebraicTopology.Spectra.Homology.LongExactSequence.CompositeZero
import StableAdams.AlgebraicTopology.Spectra.Homology.LongExactSequence.PuppeExactAtTarget
import StableAdams.AlgebraicTopology.Picard.InvertibleSpectra.SphereShift
import StableAdams.AlgebraicTopology.Localization.StableHomotopyCategory.SphereCompact
import StableAdams.AlgebraicTopology.Localization.Sphere.Spectrum.Connective
import StableAdams.AlgebraicTopology.Localization.SymmetricSpectra.LocalEquivalenceIffSmash
import StableAdams.AlgebraicTopology.Localization.SymmetricSpectra.Smashing
import StableAdams.AlgebraicTopology.Localization.SymmetricSpectra.FirstFactorScalar
import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.Monoidal.Flat
import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableEquivalence.FibrantObjects
import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.Basic
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The `p`-local homotopy lower bound for finite cell spectra and invertible `p`-local spectra

The `p`-local stable homotopy groups are `π_i^{(p)}(E) = π_i^{true}(S_(p) ∧ QE)` (**`lpi`**), with `S_(p) = Rp p` the
`p`-local sphere (`Rp_cof`, `Rp_local`). They invert `p`-local equivalences
(`WJp_iff_smash_WOmega`), vanish on zero spectra (`hom_isZero_of_weak`), and are functorial on maps of `H`
(`lpiH`).

* `lpi_cell_zero`: for an actual cell attachment `j : E ⟶ E'`, `π_i^{(p)} E = 0` and `π_i^{(p)} C(Qj) = 0` give
  `π_i^{(p)} E' = 0` (true-group exact sequence `LesTarget.sym_target` of `S_(p) ◁ Qj` and the
  cone–tensor identification `TensorCone.attIso`);
* `lpi_sphere_zero`: if `[QZ] ≅ S q` in `H` then `π_i^{(p)} Z = 0` for `i < q` (explicit shift `shiftE` and the
  vanishing of the negative stable groups of `S_(p)`, `Rp_piSeq_subsingleton`);
* **`locCellCx_lpi_lower`**, **`locCellRetract_lpi_lower`**: finite cell spectra and their `p`-local retracts are
  bounded below in `p`-local homotopy, with attaching degrees ranging over all of `ℤ`;
* **`invertible_lpi_lower`**: an invertible `p`-local spectrum and its inverse are bounded below.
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
open StableAdams.SmashingLocalization StableAdams.FiniteCellSpectra StableAdams.SectionedFibrationClassification.CWedge StableAdams.ConnectiveComplexKTheory.ModStab

variable (p : ℕ)

/-- The `p`-local sphere as a cofibrant spectrum. -/
abbrev RpC : CofSp := ⟨Rp p, Rp_cof p⟩

/-- **The `p`-local stable homotopy groups** `π_i^{(p)}(E) = π_i(S_(p) ∧ QE)`. -/
abbrev lpi (i : ℤ) (E : SymmetricSpectrum) : AddCommGrpCat := (trueGroups i).obj (Rp p ⊗ cofRep.obj E)

theorem lpi_zero (i : ℤ) {E : SymmetricSpectrum} (hE : IsZero E) : Subsingleton (lpi p i E) := by
  have hc : genI.rlp.llp (initial.to E) := by
    haveI : IsIso (initial.to E) := isIso_of_isInitial initialIsInitial hE.isInitial _
    exact MorphismProperty.llp_of_isIso _ _
  have hw : WOmega (0 : E ⟶ (0 : SymmetricSpectrum)) := by
    haveI : IsIso (0 : E ⟶ (0 : SymmetricSpectrum)) := ⟨⟨0, hE.eq_of_src _ _, (isZero_zero _).eq_of_src _ _⟩⟩
    exact MorphismProperty.of_isIso WOmega _
  exact AddCommGrpCat.isZero_iff_subsingleton.1 (CofBdry.hom_isZero_of_weak (Rp p) i hc hw)

/-- The map of `p`-local groups induced by a map of spectra. -/
abbrev lpiMap (i : ℤ) {E E' : SymmetricSpectrum} (f : E ⟶ E') : lpi p i E ⟶ lpi p i E' :=
  (trueGroups i).map (Rp p ◁ cofRep.map f)

theorem lpiMap_bijective_of_WJp (i : ℤ) {E E' : SymmetricSpectrum} (f : E ⟶ E') (hf : WJp p f) :
    Function.Bijective (lpiMap p i f) :=
  Hom.trueGroups_bij _ ((WJp_iff_smash_WOmega p f).1 hf) i

theorem subsingleton_of_bijective {A B : AddCommGrpCat} (f : A ⟶ B) (hf : Function.Bijective f)
    (hA : Subsingleton A) : Subsingleton B :=
  ⟨fun x y => by
    obtain ⟨x, rfl⟩ := hf.2 x
    obtain ⟨y, rfl⟩ := hf.2 y
    rw [Subsingleton.elim x y]⟩

theorem subsingleton_of_bijective_inv {A B : AddCommGrpCat} (f : A ⟶ B) (hf : Function.Bijective f)
    (hB : Subsingleton B) : Subsingleton A :=
  ⟨fun _ _ => hf.1 (Subsingleton.elim _ _)⟩

/-! ### The cell attachment step -/

theorem RpQ_cof (E : SymmetricSpectrum) : IsCof (Rp p ⊗ cofRep.obj E) := tensor_cof (Rp_cof p) (cofRep_cofibrant E)

theorem lpi_cell_zero (i : ℤ) {E E' : SymmetricSpectrum} (j : E ⟶ E') (hE : Subsingleton (lpi p i E))
    (hC : Subsingleton (lpi p i (qcof j))) : Subsingleton (lpi p i E') := by
  let h := Rp p ◁ cofRep.map j
  have ex := LesTarget.sym_target (RpQ_cof p E) (RpQ_cof p E') h i
  -- the cone of `h` has vanishing `π_i`
  have hw : WOmega (Rp p ◁ cofRepπ.app (qcof j)) := whiskerLeft_WOmega_of_cof' (Rp_cof p) _ (q_WOmega _)
  have h1 : Subsingleton ((trueGroups i).obj (Rp p ⊗ qcof j)) :=
    subsingleton_of_bijective _ (Hom.trueGroups_bij _ hw i) hC
  have h2 : Subsingleton ((trueGroups i).obj (attachedCone intervalSpectrum (intervalEnd 0) (intervalEnd 1) h)) :=
    subsingleton_of_bijective_inv ((trueGroups i).map (TensorCone.attIso (Rp p) (cofRep.map j)).hom)
      ((ConcreteCategory.isIso_iff_bijective _).1 inferInstance) h1
  refine ⟨fun x y => ?_⟩
  have hx := (ex x).1 (Subsingleton.elim _ _)
  have hy := (ex y).1 (Subsingleton.elim _ _)
  obtain ⟨x', rfl⟩ := hx
  obtain ⟨y', rfl⟩ := hy
  rw [Subsingleton.elim x' y']

/-! ### The cells -/

/-- `π_i(S_(p) ∧ QZ) ≅ π_i([S_(p)] ⊗ [QZ])`. -/
def lpiH_equiv (i : ℤ) (Z : SymmetricSpectrum) :
    (lpi p i Z : Type) ≃+ piH i (ob (RpC p) ⊗ ob (Hom.Kq Z)) :=
  (Φ0 i (RpC p ⊗ Hom.Kq Z)).symm.trans (pE i (μI (RpC p) (Hom.Kq Z)).symm)

theorem Rp_trueGroups_subsingleton (q : ℤ) (hq : q < 0) : Subsingleton ((trueGroups q).obj (Rp p)) := by
  have hJ : J.rlp (terminal.from (Rp p)) := MorphismProperty.antitone_rlp (J_le_Jp' p) _ (Rp_local p)
  have := isIso_piSeq_of_levelW (levelW_of_WOmega_of_rlp_terminal _ (omegaRepη_WOmega (Rp p)) hJ
    (omegaRep_rlp _)) q
  have hb : Function.Bijective ((piSeq q).map (omegaRepη.app (Rp p))) :=
    (ConcreteCategory.isIso_iff_bijective _).1 this
  exact subsingleton_of_bijective _ hb (StableAdams.PLocalPicardGroup.LocalSphere.Rp_piSeq_subsingleton p q hq)

/-- **Cells are bounded below in `p`-local homotopy**: `[QZ] ≅ S q` gives `π_i^{(p)} Z = 0` for `i < q`. -/
theorem lpi_sphere_zero {i q : ℤ} {Z : SymmetricSpectrum} (e : ob (Hom.Kq Z) ≅ hoD.S q) (h : i < q) :
    Subsingleton (lpi p i Z) := by
  have h0 : Subsingleton (piH (i - q) (ob (RpC p))) :=
    (Φ0 (i - q) (RpC p)).toEquiv.symm.subsingleton_congr.1 (Rp_trueGroups_subsingleton p (i - q) (by omega))
  have h1 : Subsingleton (piH (i - q) (ob (RpC p) ⊗ hoD.S 0)) :=
    (pE (i - q) (ρ_ (ob (RpC p)) : ob (RpC p) ⊗ 𝟙_ H ≅ ob (RpC p))).toEquiv.subsingleton_congr.2 h0
  have h2 : Subsingleton (piH i (ob (RpC p) ⊗ hoD.S q)) :=
    (shiftE (ob (RpC p)) q i).toEquiv.subsingleton_congr.2 h1
  have h3 : Subsingleton (piH i (ob (RpC p) ⊗ ob (Hom.Kq Z))) :=
    (pE i (whiskerLeftIso (ob (RpC p)) e)).toEquiv.subsingleton_congr.2 h2
  exact (lpiH_equiv p i Z).toEquiv.subsingleton_congr.2 h3

/-! ### Finite cell spectra and their retracts -/

theorem locCellCx_lpi_lower {E : SymmetricSpectrum} (h : IsLocCellCx p E) :
    ∃ a : ℤ, ∀ i : ℤ, i < a → Subsingleton (lpi p i E) := by
  induction h with
  | zero hE => exact ⟨0, fun i _ => lpi_zero p i hE⟩
  | @cell E E' j q he _ ih =>
    obtain ⟨a, ha⟩ := ih
    obtain ⟨e⟩ := he
    exact ⟨min a q, fun i hi => lpi_cell_zero p i j (ha i (by omega)) (lpi_sphere_zero p e (by omega))⟩
  | @weq E E' w hw _ ih =>
    obtain ⟨a, ha⟩ := ih
    exact ⟨a, fun i hi => subsingleton_of_bijective _ (lpiMap_bijective_of_WJp p i w hw) (ha i hi)⟩
  | @weqInv E E' w hw _ ih =>
    obtain ⟨a, ha⟩ := ih
    exact ⟨a, fun i hi => subsingleton_of_bijective_inv _ (lpiMap_bijective_of_WJp p i w hw) (ha i hi)⟩

/-- The map of `p`-local groups induced by a map of `H`. -/
def lpiH (i : ℤ) {X Y : SymmetricSpectrum} (φ : ob (Hom.Kq X) ⟶ ob (Hom.Kq Y)) : ↑(lpi p i X) → ↑(lpi p i Y) :=
  fun x => (lpiH_equiv p i Y).symm (pmap i (ob (RpC p) ◁ φ) (lpiH_equiv p i X x))

theorem lpiH_comp (i : ℤ) {X Y Z : SymmetricSpectrum} (φ : ob (Hom.Kq X) ⟶ ob (Hom.Kq Y))
    (ψ : ob (Hom.Kq Y) ⟶ ob (Hom.Kq Z)) (x : lpi p i X) : lpiH p i ψ (lpiH p i φ x) = lpiH p i (φ ≫ ψ) x := by
  unfold lpiH
  rw [AddEquiv.apply_symm_apply, ← pmap_comp, ← MonoidalCategory.whiskerLeft_comp]

theorem lpiH_qmap (i : ℤ) {X Y : SymmetricSpectrum} (f : X ⟶ Y) (x : lpi p i X) :
    lpiH p i (cofibrantToMonoidalHo.map (Hom.qmap f)) x = lpiMap p i f x := by
  have hμ := Functor.LaxMonoidal.μ_natural_right cofibrantToMonoidalHo (RpC p) (Hom.qmap f)
  have KEY : (μI (RpC p) (Hom.Kq X)).inv ≫ ob (RpC p) ◁ cofibrantToMonoidalHo.map (Hom.qmap f) =
      cofibrantToMonoidalHo.map (RpC p ◁ Hom.qmap f) ≫ (μI (RpC p) (Hom.Kq Y)).inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
    exact hμ
  let z := (Φ0 i (RpC p ⊗ Hom.Kq X)).symm x
  have e1 : pmap i (ob (RpC p) ◁ cofibrantToMonoidalHo.map (Hom.qmap f)) (pmap i (μI (RpC p) (Hom.Kq X)).inv z) =
      pmap i (μI (RpC p) (Hom.Kq Y)).inv (pmap i (cofibrantToMonoidalHo.map (RpC p ◁ Hom.qmap f)) z) := by
    rw [← pmap_comp, ← pmap_comp, KEY]
  have e2 : pmap i (cofibrantToMonoidalHo.map (RpC p ◁ Hom.qmap f)) z =
      (Φ0 i (RpC p ⊗ Hom.Kq Y)).symm (lpiMap p i f x) := by
    rw [AddEquiv.eq_symm_apply, Φ0_natural, AddEquiv.apply_symm_apply]
    rfl
  change (lpiH_equiv p i Y).symm (pmap i (ob (RpC p) ◁ cofibrantToMonoidalHo.map (Hom.qmap f))
    (pmap i (μI (RpC p) (Hom.Kq X)).inv z)) = _
  rw [e1, e2, AddEquiv.symm_apply_eq]
  rfl

theorem lpiH_injective_of_retract (i : ℤ) {X E : SymmetricSpectrum}
    (ι : ob (Hom.Kq X) ⟶ ob (Hom.Kq (Lc p E))) (r : ob (Hom.Kq (Lc p E)) ⟶ ob (Hom.Kq (Lc p X)))
    (hir : ι ≫ r = locUnitH p X) : Function.Injective (lpiH p i ι) := by
  intro x y hxy
  have h := congrArg (lpiH p i r) hxy
  rw [lpiH_comp, lpiH_comp, hir, locUnitH, lpiH_qmap, lpiH_qmap] at h
  exact (lpiMap_bijective_of_WJp p i _ (centralUnit_WJp p X)).1 h

theorem locCellRetract_lpi_lower {X : SymmetricSpectrum} (h : IsLocCellRetract p X) :
    ∃ a : ℤ, ∀ i : ℤ, i < a → Subsingleton (lpi p i X) := by
  obtain ⟨E, hE, ι, r, hir⟩ := h
  obtain ⟨a, ha⟩ := locCellCx_lpi_lower p hE
  refine ⟨a, fun i hi => ?_⟩
  have hL : Subsingleton (lpi p i (Lc p E)) :=
    subsingleton_of_bijective _ (lpiMap_bijective_of_WJp p i _ (centralUnit_WJp p E)) (ha i hi)
  exact ⟨fun x y => lpiH_injective_of_retract p i ι r hir (Subsingleton.elim _ _)⟩

/-- **An invertible `p`-local spectrum and its inverse are bounded below in `p`-local homotopy.** -/
theorem invertible_lpi_lower {X Y : SymmetricSpectrum}
    (e : obP p (QcF.obj X) ⊗ obP p (QcF.obj Y) ≅ 𝟙_ (HP p)) :
    (∃ a : ℤ, ∀ i : ℤ, i < a → Subsingleton (lpi p i X)) ∧ (∃ a : ℤ, ∀ i : ℤ, i < a → Subsingleton (lpi p i Y)) :=
  ⟨locCellRetract_lpi_lower p (invertible_isLocCellRetract p e).1,
    locCellRetract_lpi_lower p (invertible_isLocCellRetract p e).2⟩

/-! ### Comparison with the homotopy groups of the central reflection -/

/-- **`π_i^{(p)} E` vanishes iff `π_i(L_p E)` vanishes**, for the actual central reflection `L_p E`. -/
theorem lpi_subsingleton_iff (i : ℤ) (E : SymmetricSpectrum) :
    Subsingleton (lpi p i E) ↔ Subsingleton ((trueGroups i).obj (Lc p E)) := by
  have hQ : (Jp p).rlp (terminal.from (cofRep.obj (Lc p E))) := cofRep_local p (Lc_local p E)
  have hu : WOmega (unitX p (cofRep.obj (Lc p E))) :=
    WOmega_of_WJp_of_local p _ (unitX_WJp p (cofRep_cofibrant _)) (omegaRep_local_of_rlp_Jp p hQ)
      (smash_omega_local p (cofRep_cofibrant _))
  have b1 := lpiMap_bijective_of_WJp p i _ (centralUnit_WJp p E)
  have b2 := Hom.trueGroups_bij _ hu i
  have b3 := Hom.trueGroups_bij _ (q_WOmega (Lc p E)) i
  constructor
  · intro h
    exact subsingleton_of_bijective _ b3 (subsingleton_of_bijective_inv _ b2 (subsingleton_of_bijective _ b1 h))
  · intro h
    exact subsingleton_of_bijective_inv _ b1 (subsingleton_of_bijective _ b2 (subsingleton_of_bijective_inv _ b3 h))

end StableAdams.PLocalPicardGroup.InvertibleSpectra
