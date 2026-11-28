module

public import StableAdams.AlgebraicTopology.Spectra.Symmetric.MappingCylinder.Basic
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.Fibration.CornerMap
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.Monoidal.LevelPushoutProduct
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.SuspensionSpectrum.Monoidal
import Mathlib.CategoryTheory.EffectiveEpi.Comp
import Mathlib.CategoryTheory.ExtremalEpi
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.Spectra.Symmetric.Free.Smash.RightUnitor
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The library mapping cylinder as a generic cylinder, and smashing cylinders with free spectra

* `cylInclArrowIso`: the bottom inclusion `cylIncl f` of the library mapping cylinder
  (`spTensor`, `tensorUnitIso`) is isomorphic, as an arrow, to the generic cylinder inclusion
  `gIncl` on the cylinder object `F₀ I₊` with endpoints `𝟙 ≅ F₀S⁰ ⟶ F₀I₊` (via `tkIso` and the
  relative right unitor `relFreeIso_inv_unitor`).
* `freeWIso`: `F_nB ∧ F_aS⁰ ≅ F_{n+a}B`, natural in `B`.
* `cylFreeWhiskerIso`: `c(F_n d) ∧ F_aS⁰ ≅ c(F_{n+a} d)` as arrows, for every based map `d`.
-/

open CategoryTheory MonoidalCategory Limits

namespace StableAdams.ConnectiveComplexKTheory.SymStab

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymSp StableAdams.SectionedFibrationClassification.SymSp.ProjLevel StableAdams.SectionedFibrationClassification.SymStab
  ModLim RelSmash GCyl

local notation "𝕊" => SymmetricSequence.sphere

/-- `A ⊗ F₀S⁰ ≅ A ⊗ F₀S⁰ ≅ A`: the module tensor identification of the cylinder unit. -/
theorem relFreeIso_inv_tensorUnitIso (A : SymmetricSpectrum) :
    (relFreeIso 𝕊 A ((seqFree 0).obj (𝟙_ PointedSSet.{0}))).inv ≫
        A ◁ freeZeroUnitIso.hom ≫ (ρ_ A).hom = (tensorUnitIso A).hom :=
  relFreeIso_inv_unitor 𝕊 A _ unitSeqIso.hom freeZeroUnitIso.hom freeZeroUnitIso_hom_hom

/-- The cylinder object `F₀ I₊`. -/
noncomputable abbrev cylI : SymmetricSpectrum := (freeSpectrum 0).obj Iplus

/-- The endpoints `𝟙 ≅ F₀S⁰ ⟶ F₀I₊`. -/
noncomputable def cylE (i : Fin 2) : 𝟙_ SymmetricSpectrum ⟶ cylI :=
  freeZeroUnitIso.inv ≫ (freeSpectrum 0).map (endpt i)

/-- `A ⊗ K ≅ A ∧_𝕊 F₀K`, the inverse component of `tkIso`. -/
noncomputable abbrev tkI (A : SymmetricSpectrum) (K : PointedSSet.{0}) :
    (spTensor.obj A).obj K ≅ A ⊗ (freeSpectrum 0).obj K :=
  ((tkIso.app A).app K).symm

@[reassoc]
lemma tkI_natural (A : SymmetricSpectrum) {K L : PointedSSet.{0}} (j : K ⟶ L) :
    (spTensor.obj A).map j ≫ (tkI A L).hom = (tkI A K).hom ≫ A ◁ (freeSpectrum 0).map j := by
  have h : ((tkIso.app A).app K).hom ≫ (spTensor.obj A).map j =
      (TK.obj A).map j ≫ ((tkIso.app A).app L).hom := ((tkIso.app A).hom.naturality j).symm
  rw [Iso.symm_hom, Iso.symm_hom, ← cancel_epi ((tkIso.app A).app K).hom,
    Iso.hom_inv_id_assoc, ← Category.assoc, h, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rfl

lemma tkI_tensorUnitIso (A : SymmetricSpectrum) :
    (tkI A (𝟙_ PointedSSet.{0})).hom ≫ A ◁ freeZeroUnitIso.hom ≫ (ρ_ A).hom =
      (tensorUnitIso A).hom :=
  relFreeIso_inv_tensorUnitIso A

lemma tensorUnitIso_inv_tkI (A : SymmetricSpectrum) :
    (tensorUnitIso A).inv ≫ (tkI A (𝟙_ PointedSSet.{0})).hom =
      (ρ_ A).inv ≫ A ◁ freeZeroUnitIso.inv := by
  rw [Iso.inv_comp_eq, ← tkI_tensorUnitIso, Category.assoc, Category.assoc,
    Iso.hom_inv_id_assoc, MonoidalCategory.whiskerLeft_hom_inv, Category.comp_id]

lemma cylIncl_left (A : SymmetricSpectrum) :
    ((tensorUnitIso A).inv ≫ (spTensor.obj A).map (endpt 0)) ≫ (tkI A Iplus).hom =
      (ρ_ A).inv ≫ A ◁ cylE 0 := by
  rw [Category.assoc, tkI_natural, ← Category.assoc, tensorUnitIso_inv_tkI, Category.assoc, cylE,
    MonoidalCategory.whiskerLeft_comp]

/-- **The library mapping cylinder is the generic cylinder on `F₀ I₊`.** -/
noncomputable def cylInclArrowIso {A B : SymmetricSpectrum} (f : A ⟶ B) :
    Arrow.mk (cylIncl f) ≅ Arrow.mk (gIncl cylI (cylE 0) (cylE 1) f) :=
  pushoutInlArrowIso (tkI A (𝟙_ PointedSSet.{0}) ≪≫ whiskerLeftIso A freeZeroUnitIso)
    (tkI A Iplus) (Iso.refl B)
    (by
      rw [Iso.trans_hom, whiskerLeftIso_hom, cylE, Category.assoc, tkI_natural,
        MonoidalCategory.whiskerLeft_comp, MonoidalCategory.whiskerLeft_hom_inv_assoc])
    (by
      rw [Iso.trans_hom, whiskerLeftIso_hom, Iso.refl_hom, Category.comp_id, ← tkI_tensorUnitIso]
      simp only [Category.assoc])
    _ _ (by rw [cylIncl, Category.assoc]) (by rw [gIncl, Category.assoc]) (cylIncl_left A)

/-- `F_nB ∧ F_aS⁰ ≅ F_{n+a}(B ∧ S⁰) ≅ F_{n+a}B`. -/
noncomputable def freeWIso (n a : ℕ) (B : PointedSSet.{0}) :
    (freeSpectrum n).obj B ⊗ (freeSpectrum a).obj (𝟙_ PointedSSet.{0}) ≅ (freeSpectrum (n + a)).obj B :=
  freeFreeIso n a B (𝟙_ PointedSSet.{0}) ≪≫ (freeSpectrum (n + a)).mapIso (ρ_ B)

lemma freeWIso_natural (n a : ℕ) {K L : PointedSSet.{0}} (d : K ⟶ L) :
    (freeSpectrum n).map d ▷ (freeSpectrum a).obj (𝟙_ PointedSSet.{0}) ≫ (freeWIso n a L).hom =
      (freeWIso n a K).hom ≫ (freeSpectrum (n + a)).map d := by
  have h := freeFreeIso_natural n a d (𝟙 (𝟙_ PointedSSet.{0}))
  rw [CategoryTheory.Functor.map_id, tensorHom_id, tensorHom_id] at h
  simp only [freeWIso, Iso.trans_hom, Functor.mapIso_hom]
  rw [reassoc_of% h, ← Functor.map_comp, rightUnitor_naturality, Functor.map_comp, Category.assoc]

noncomputable def cylW1 (n a : ℕ) {K L : PointedSSet.{0}} (d : K ⟶ L) :
    Arrow.mk (cylIncl ((freeSpectrum n).map d) ▷ (freeSpectrum a).obj (𝟙_ PointedSSet.{0})) ≅
      Arrow.mk (gIncl cylI (cylE 0) (cylE 1) ((freeSpectrum n).map d) ▷
        (freeSpectrum a).obj (𝟙_ PointedSSet.{0})) :=
  arrowWhiskerIso (cylInclArrowIso ((freeSpectrum n).map d)) _

noncomputable def cylW2 (n a : ℕ) {K L : PointedSSet.{0}} (d : K ⟶ L) :
    Arrow.mk (gIncl cylI (cylE 0) (cylE 1) ((freeSpectrum n).map d) ▷
        (freeSpectrum a).obj (𝟙_ PointedSSet.{0})) ≅
      Arrow.mk (gIncl cylI (cylE 0) (cylE 1) ((freeSpectrum n).map d ▷
        (freeSpectrum a).obj (𝟙_ PointedSSet.{0}))) :=
  gInclWhiskerIso _ _

noncomputable def cylW3 (n a : ℕ) {K L : PointedSSet.{0}} (d : K ⟶ L) :
    Arrow.mk (gIncl cylI (cylE 0) (cylE 1) ((freeSpectrum n).map d ▷
        (freeSpectrum a).obj (𝟙_ PointedSSet.{0}))) ≅
      Arrow.mk (gIncl cylI (cylE 0) (cylE 1) ((freeSpectrum (n + a)).map d)) :=
  gInclArrowIso cylI (cylE 0) (cylE 1) _ _ (freeWIso n a K) (freeWIso n a L)
    (freeWIso_natural n a d)

/-- **`c(F_n d) ∧ F_aS⁰ ≅ c(F_{n+a} d)`** as arrows, for every based map `d`. -/
noncomputable def cylFreeWhiskerIso (n a : ℕ) {K L : PointedSSet.{0}} (d : K ⟶ L) :
    Arrow.mk (cylIncl ((freeSpectrum n).map d) ▷ (freeSpectrum a).obj (𝟙_ PointedSSet.{0})) ≅
      Arrow.mk (cylIncl ((freeSpectrum (n + a)).map d)) :=
  cylW1 n a d ≪≫ cylW2 n a d ≪≫ cylW3 n a d ≪≫
    (cylInclArrowIso ((freeSpectrum (n + a)).map d)).symm

end StableAdams.ConnectiveComplexKTheory.SymStab
