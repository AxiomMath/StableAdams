module

public import StableAdams.AlgebraicTopology.Spectra.Homology.LongExactSequence.TensorMappingCone
public import Mathlib.Algebra.Exact.Basic
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.Spectra.Homology.LongExactSequence.BoundaryNaturality
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The actual Puppe sequence tensored with a cofibrant spectrum

* **`CofiberExactH`**: for every map
  `h : A ⟶ B` of cofibrant spectra, the true groups in `H` of the actual Puppe sequence
  `[A] → [B] → [C(h)] →∂ L ⊗ [A]` (`attachedBase`, the actual collapse `cofBdry`) are exact at all three spots;
* `exact_transfer`: exactness transported along a ladder of bijections;
* `cofHom_whisker`, `base_square`, **`bdry_square`**: the Puppe sequence of `M ◁ h` is the `M`-tensor of the Puppe
  sequence of `h` through `μ`, the actual `C(M ◁ h) ≅ M ⊗ C(h)` (`TensorCone`) and `eM` (hexagon);
* **`tensor_exact`**: under `CofiberExactH`, `π_*(M ⊗ −)` of the actual Puppe sequence is exact, with the boundary
  `bdryM`.
-/

open CategoryTheory Limits MonoidalCategory MorphismProperty HomotopicalAlgebra

set_option backward.isDefEq.respectTransparency false

attribute [-instance] CategoryTheory.catToReflQuiver

noncomputable section

namespace StableAdams.AlgebraicPermutativeCategories.CoefProduct.CofBdry

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymStab StableAdams.ConnectiveComplexKTheory.SymStab StableAdams.ConnectiveComplexKTheory.ModStab
open StableAdams.MonoidalStableHomotopyCategory StableAdams.SymmetricMonoidalLocalization.DerivedSymmetric StableAdams.AlgebraicPermutativeCategories.CoefProduct.Ho StableAdams.SectionedFibrationClassification.SymSp
open StableAdams.SectionedFibrationClassification.CWedge StableAdams.IntervalObjectMappingCone StableAdams.AlgebraicPermutativeCategories.CoefProduct.TensorCone

/-- The inclusion `B ⟶ C(h)` as a map of cofibrant spectra. -/
abbrev baseC {A B : CofSp} (h : A.obj ⟶ B.obj) : B ⟶ cofC h :=
  cofHom (X := B) (Y := cofC h) (attachedBase intervalSpectrum (intervalEnd 0) (intervalEnd 1) h)

/-- The true groups of the actual Puppe sequence
of a map of cofibrant spectra are exact. -/
def CofiberExactH : Prop :=
  ∀ (A B : CofSp) (h : A.obj ⟶ B.obj) (q : ℤ),
    Function.Exact (pmap q (cofibrantToMonoidalHo.map (cofHom (X := A) (Y := B) h)))
        (pmap q (cofibrantToMonoidalHo.map (baseC h))) ∧
      Function.Exact (pmap (q + 1) (cofibrantToMonoidalHo.map (baseC h))) (bdry q (cofBdry h)) ∧
      Function.Exact (bdry q (cofBdry h)) (pmap q (cofibrantToMonoidalHo.map (cofHom (X := A) (Y := B) h)))

/-- Exactness along a ladder of bijections. -/
theorem exact_transfer {X Y Z X' Y' Z' : Type*} [Zero Z] [Zero Z'] {f : X → Y} {g : Y → Z} {f' : X' → Y'}
    {g' : Y' → Z'} (ex : X → X') (ey : Y → Y') (ez : Z → Z') (hx : Function.Surjective ex)
    (hy : Function.Bijective ey) (hz : Function.Injective ez) (hz0 : ez 0 = 0) (s1 : ∀ x, f' (ex x) = ey (f x))
    (s2 : ∀ y, g' (ey y) = ez (g y)) (h : Function.Exact f g) : Function.Exact f' g' := by
  intro y'
  obtain ⟨y, rfl⟩ := hy.2 y'
  rw [s2]
  constructor
  · intro h0
    obtain ⟨x, hx'⟩ := (h y).1 (hz (h0.trans hz0.symm))
    exact ⟨ex x, by rw [s1, hx']⟩
  · rintro ⟨x', hx'⟩
    obtain ⟨x, rfl⟩ := hx x'
    rw [s1] at hx'
    rw [← hy.1 hx', (h (f x)).2 ⟨x, rfl⟩, hz0]

variable (M : CofSp)

set_option backward.isDefEq.respectTransparency true in
theorem cofHom_whisker {A B : CofSp} (h : A.obj ⟶ B.obj) :
    cofHom (X := M ⊗ A) (Y := M ⊗ B) (M.obj ◁ h) = M ◁ cofHom (X := A) (Y := B) h := by
  apply (ObjectProperty.fullyFaithfulι IsCof).map_injective
  simp only [ObjectProperty.ι_map]
  rw [Hom.cofHom_hom, whiskerLeft_hom, Hom.cofHom_hom]

/-- The `H`-isomorphism `[C(M ◁ h)] ≅ [M] ⊗ [C(h)]`. -/
def φC {A B : CofSp} (h : A.obj ⟶ B.obj) :
    ob (cofC (A := M ⊗ A) (B := M ⊗ B) (M.obj ◁ h)) ≅ ob M ⊗ ob (cofC h) :=
  cofibrantToMonoidalHo.mapIso (cofIso (X := cofC (A := M ⊗ A) (B := M ⊗ B) (M.obj ◁ h)) (Y := M ⊗ cofC h)
    (attIso M.obj h)) ≪≫ (μI M (cofC h)).symm

theorem map_square {A B : CofSp} (h : A.obj ⟶ B.obj) :
    (μI M A).inv ≫ ob M ◁ cofibrantToMonoidalHo.map (cofHom (X := A) (Y := B) h) =
      cofibrantToMonoidalHo.map (cofHom (X := M ⊗ A) (Y := M ⊗ B) (M.obj ◁ h)) ≫ (μI M B).inv := by
  have hμ := Hom.μI_natural (𝟙 M) (cofHom (X := A) (Y := B) h)
  rw [CategoryTheory.Functor.map_id, id_tensorHom, id_tensorHom] at hμ
  rw [Iso.inv_comp_eq, cofHom_whisker, ← Category.assoc, ← hμ, Category.assoc, Iso.hom_inv_id, Category.comp_id]

set_option backward.isDefEq.respectTransparency true in
theorem base_point {A B : CofSp} (h : A.obj ⟶ B.obj) :
    baseC (A := M ⊗ A) (B := M ⊗ B) (M.obj ◁ h) ≫
        (cofIso (X := cofC (A := M ⊗ A) (B := M ⊗ B) (M.obj ◁ h)) (Y := M ⊗ cofC h) (attIso M.obj h)).hom =
      M ◁ baseC h := by
  apply (ObjectProperty.fullyFaithfulι IsCof).map_injective
  simp only [ObjectProperty.ι_map]
  rw [ObjectProperty.FullSubcategory.comp_hom, whiskerLeft_hom]
  erw [Hom.cofHom_hom, Hom.cofHom_hom, Hom.cofHom_hom]
  exact attIso_base M.obj h

theorem base_square {A B : CofSp} (h : A.obj ⟶ B.obj) :
    (μI M B).inv ≫ ob M ◁ cofibrantToMonoidalHo.map (baseC h) =
      cofibrantToMonoidalHo.map (baseC (A := M ⊗ A) (B := M ⊗ B) (M.obj ◁ h)) ≫ (φC M h).hom := by
  have hμ := Hom.μI_natural (𝟙 M) (baseC h)
  rw [CategoryTheory.Functor.map_id, id_tensorHom, id_tensorHom] at hμ
  unfold φC
  rw [Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, ← Category.assoc, ← Functor.map_comp, base_point,
    Iso.inv_comp_eq, ← Category.assoc, ← hμ, Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- The hexagon for `eM`. -/
theorem hexM (X Y Z : H) : X ◁ (β_ Y Z).hom ≫ eM X Z Y = (α_ X Y Z).inv ≫ (β_ (X ⊗ Y) Z).hom := by
  rw [BraidedCategory.braiding_tensor_left_hom]
  simp [eM]

/-- The point-set collapse square with the sphere identification. -/
theorem collapse_point {A B : SymmetricSpectrum} (h : A ⟶ B) {S : SymmetricSpectrum}
    (e : (freeSpectrum 0).obj PointedSSet.circle ⟶ S) :
    attachedCollapse intervalSpectrum (intervalEnd 0) (intervalEnd 1) (M.obj ◁ h) ≫ (suspTensorIso (M.obj ⊗ A)).hom ≫
        (M.obj ⊗ A) ◁ e =
      (attIso M.obj h).hom ≫ M.obj ◁ (attachedCollapse intervalSpectrum (intervalEnd 0) (intervalEnd 1) h ≫
        (suspTensorIso A).hom ≫ A ◁ e) ≫ (α_ M.obj A _).inv := by
  rw [reassoc_of% attIso_collapse M.obj h]
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc, associator_inv_naturality_right]

set_option backward.isDefEq.respectTransparency true in
theorem assoc_inv_hom (X Y Z : CofSp) : (α_ X Y Z).inv.hom = (α_ X.obj Y.obj Z.obj).inv := rfl

set_option maxHeartbeats 1600000 in
/-- The point-set collapse square in `CofSp`. -/
theorem collapse_cof {A B : CofSp} (h : A.obj ⟶ B.obj) :
    cofHom (X := cofC (A := M ⊗ A) (B := M ⊗ B) (M.obj ◁ h)) (Y := SA (M ⊗ A))
        (attachedCollapse intervalSpectrum (intervalEnd 0) (intervalEnd 1) (M.obj ◁ h)) ≫
        (cofIso (suspSphIso (M ⊗ A))).hom =
      (cofIso (X := cofC (A := M ⊗ A) (B := M ⊗ B) (M.obj ◁ h)) (Y := M ⊗ cofC h) (attIso M.obj h)).hom ≫
        M ◁ (cofHom (X := cofC h) (Y := SA A) (attachedCollapse intervalSpectrum (intervalEnd 0) (intervalEnd 1) h) ≫
          (cofIso (suspSphIso A)).hom) ≫ (α_ M A (Fc 0 (sphK 1 (𝟙_ PointedSSet.{0})))).inv := by
  apply (ObjectProperty.fullyFaithfulι IsCof).map_injective
  simp only [ObjectProperty.ι_map]
  rw [ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.FullSubcategory.comp_hom,
    ObjectProperty.FullSubcategory.comp_hom, whiskerLeft_hom, ObjectProperty.FullSubcategory.comp_hom, assoc_inv_hom]
  erw [cofIso_hom, cofIso_hom, cofIso_hom, Hom.cofHom_hom, Hom.cofHom_hom, Hom.cofHom_hom, Hom.cofHom_hom,
    Hom.cofHom_hom]
  unfold suspSphIso
  simp only [Iso.trans_hom, whiskerLeftIso_hom]
  exact collapse_point M h _

set_option maxHeartbeats 1600000 in
/-- **The boundary square**: the actual boundary of `M ◁ h` is `M ◁ ∂_h` followed by moving `L` to the front. -/
theorem bdry_square {A B : CofSp} (h : A.obj ⟶ B.obj) :
    cofBdry (A := M ⊗ A) (B := M ⊗ B) (M.obj ◁ h) ≫ hoD.L ◁ (μI M A).inv =
      (φC M h).hom ≫ ob M ◁ cofBdry h ≫ eM (ob M) hoD.L (ob A) := by
  have hp := congrArg cofibrantToMonoidalHo.map (collapse_cof M h)
  simp only [Functor.map_comp, Functor.Monoidal.map_whiskerLeft, Functor.Monoidal.map_associator_inv] at hp
  unfold cofBdry suspH φC
  simp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Category.assoc, MonoidalCategory.whiskerLeft_comp]
  rw [← BraidedCategory.braiding_naturality_left, hexM]
  simp only [Functor.Monoidal.μIso_inv] at hp ⊢
  rw [reassoc_of% hp]
  simp only [Category.assoc, Functor.Monoidal.μ_δ_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc]
  congr 3
  erw [← comp_whiskerRight_assoc, Functor.Monoidal.μ_δ, MonoidalCategory.id_whiskerRight, Category.id_comp]
  rfl

/-- `bdryM` along a precomposition. -/
theorem bdryM_pre (i : ℤ) (N : H) {Z' Z X : H} (g : Z' ⟶ Z) (δ : Z ⟶ hoD.L ⊗ X) (z : piH (i + 1) (N ⊗ Z')) :
    bdryM i N (g ≫ δ) z = bdryM i N δ (pmap (i + 1) (N ◁ g) z) := by
  unfold bdryM
  rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, bdry_pre]

/-- **The tensored Puppe sequence is exact**, given `CofiberExactH`. -/
theorem tensor_exact (hE : CofiberExactH) {A B : CofSp} (h : A.obj ⟶ B.obj) (q : ℤ) :
    Function.Exact (pmap q (ob M ◁ cofibrantToMonoidalHo.map (cofHom (X := A) (Y := B) h)))
        (pmap q (ob M ◁ cofibrantToMonoidalHo.map (baseC h))) ∧
      Function.Exact (pmap (q + 1) (ob M ◁ cofibrantToMonoidalHo.map (baseC h))) (bdryM q (ob M) (cofBdry h)) ∧
      Function.Exact (bdryM q (ob M) (cofBdry h))
        (pmap q (ob M ◁ cofibrantToMonoidalHo.map (cofHom (X := A) (Y := B) h))) := by
  obtain ⟨e1, e2, e3⟩ := hE (M ⊗ A) (M ⊗ B) (M.obj ◁ h) q
  have bA := fun r => pmap_iso_bijective r (μI M A).symm
  have bB := fun r => pmap_iso_bijective r (μI M B).symm
  have bC := fun r => pmap_iso_bijective r (φC M h)
  have sq1 : ∀ r x, pmap r (ob M ◁ cofibrantToMonoidalHo.map (cofHom (X := A) (Y := B) h)) (pmap r (μI M A).inv x) =
      pmap r (μI M B).inv (pmap r (cofibrantToMonoidalHo.map (cofHom (X := M ⊗ A) (Y := M ⊗ B) (M.obj ◁ h))) x) :=
    fun r x => by rw [← pmap_comp, ← pmap_comp, map_square]
  have sq2 : ∀ r y, pmap r (ob M ◁ cofibrantToMonoidalHo.map (baseC h)) (pmap r (μI M B).inv y) =
      pmap r (φC M h).hom (pmap r (cofibrantToMonoidalHo.map (baseC (A := M ⊗ A) (B := M ⊗ B) (M.obj ◁ h))) y) :=
    fun r y => by rw [← pmap_comp, ← pmap_comp, base_square]
  have sq3 : ∀ w, bdryM q (ob M) (cofBdry h) (pmap (q + 1) (φC M h).hom w) =
      pmap q (μI M A).inv (bdry q (cofBdry (A := M ⊗ A) (B := M ⊗ B) (M.obj ◁ h)) w) := fun w => by
    rw [← bdry_natural, bdry_square, bdry_pre]
    rfl
  refine ⟨?_, ?_, ?_⟩
  · exact exact_transfer _ _ _ (bA q).2 (bB q) (bC q).1 (map_zero _) (sq1 q) (sq2 q) e1
  · exact exact_transfer _ _ _ (bB (q + 1)).2 (bC (q + 1)) (bA q).1 (map_zero _) (sq2 (q + 1)) sq3 e2
  · exact exact_transfer _ _ _ (bC (q + 1)).2 (bA q) (bB q).1 (map_zero _) sq3 (sq1 q) e3

end StableAdams.AlgebraicPermutativeCategories.CoefProduct.CofBdry
