module

public import StableAdams.AlgebraicTopology.Spectra.FiniteCell.PLocalRetract
public import StableAdams.AlgebraicTopology.Spectra.Homology.LongExactSequence.BoundaryLinear
import Mathlib.RingTheory.Coalgebra.IsFrobenius
import Mathlib.RingTheory.HopfAlgebra.Basic
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.Spectra.Homology.LongExactSequence.BoundaryCoefficientChange
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Linear coefficient homology of the canonical spheres

The actual homology boundary `hbdry` is `Coef K`-linear for every boundary (`Hom.hbdry_smul`),
and the action of a strict class `[g]` is change of coefficients
along `λ⁻¹ ≫ g ▷ K ≫ μ` (`Hom.smul_cls_cmap`, `Hom.hat_cmap`).

* **`hH_smul`**, **`hHA`**: the homology map of any `H`-morphism `[QX] ⟶ [QY]` is `A`-linear;
* **`uIso_smul`**, **`unitLinEquiv`**: `H₀(𝕊; A) ≃ₗ[A] A` (`uIso` and the chart);
* **`sphStepA`**: `H_{i+1}(sph (q+1); A) ≃ₗ[A] H_i(sph q; A)`, the actual linear boundary along
  `[Q sph (q+1)] ≅ S (q+1) ≅ L ⊗ S q ≅ L ⊗ [Q sph q]`; **`sph_linear_shift`**, **`sph_linEquiv`**:
  `H_q(sph q; A) ≃ₗ[A] A` for every `q : ℤ`;
* **`sph_homology_fg`**: every `H_i(sph q; A)` is a finitely generated `A`-module.
-/

open CategoryTheory Limits MonoidalCategory MorphismProperty HomotopicalAlgebra MonObj

set_option backward.isDefEq.respectTransparency false

attribute [-instance] CategoryTheory.catToReflQuiver

noncomputable section

namespace StableAdams.PLocalPicardGroup.InvertibleSpectra

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymStab StableAdams.ConnectiveComplexKTheory.SymStab StableAdams.ConnectiveComplexKTheory.ModStab
open StableAdams.SectionedFibrationClassification.CWedge StableAdams.AlgebraicPermutativeCategories.CoefProduct StableAdams.AlgebraicPermutativeCategories.CoefProduct.Ho StableAdams.AlgebraicPermutativeCategories.CoefProduct.CofBdry
open StableAdams.SectionedFibrationClassification.SymSp StableAdams.SectionedFibrationClassification.SymSp.ProjLevel StableAdams.SmashingLocalization StableAdams.MonoidalStableHomotopyCategory
open StableAdams.SymmetricMonoidalLocalization.CentralMonoidal StableAdams.SymmetricMonoidalLocalization.DerivedSymmetric

attribute [local instance] stableModelStructure

/-! ### Linearity of homology of `H`-maps -/

section Lin

variable (K : SymmetricSpectrum) [MonObj K] [IsFibrant K]

/-- **The homology map of an `H`-morphism commutes with the coefficient action.** -/
theorem hH_smul (n : ℤ) {X Y : SymmetricSpectrum} (φ : ob (Hom.Kq X) ⟶ ob (Hom.Kq Y)) (a : Coef K)
    (x : Hom.hom K n X) : hH K n φ (Hom.smul K n a x) = Hom.smul K n a (hH K n φ x) := by
  obtain ⟨g, rfl⟩ := Hom.cls_surjective K a
  rw [Hom.smul_cls_cmap, Hom.smul_cls_cmap]
  set c := Hom.cmap (Hom.lself K g) n
  have h1 : Hom.hat K n (c X x) =
      pmap n (cofibrantToMonoidalHo.map (Hom.qφ (Hom.lself K g)) ▷ ob (Hom.Kq X)) (Hom.hat K n x) :=
    Hom.hat_cmap _ n x
  have h2 : Hom.hat K n (c Y (hH K n φ x)) =
      pmap n (cofibrantToMonoidalHo.map (Hom.qφ (Hom.lself K g)) ▷ ob (Hom.Kq Y)) (Hom.hat K n (hH K n φ x)) :=
    Hom.hat_cmap _ n _
  have h3 : Hom.hat K n (hH K n φ x) = pmap n (ob (Hom.Kq K) ◁ φ) (Hom.hat K n x) :=
    (hatE K n Y).apply_symm_apply _
  have h4 : Hom.hat K n (hH K n φ (c X x)) = pmap n (ob (Hom.Kq K) ◁ φ) (Hom.hat K n (c X x)) :=
    (hatE K n Y).apply_symm_apply _
  have h5 : pmap n (ob (Hom.Kq K) ◁ φ)
      (pmap n (cofibrantToMonoidalHo.map (Hom.qφ (Hom.lself K g)) ▷ ob (Hom.Kq X)) (Hom.hat K n x)) =
      pmap n (cofibrantToMonoidalHo.map (Hom.qφ (Hom.lself K g)) ▷ ob (Hom.Kq Y))
        (pmap n (ob (Hom.Kq K) ◁ φ) (Hom.hat K n x)) := by
    rw [← pmap_comp, ← pmap_comp, whisker_exchange]
  apply (Hom.hat_bijective K n Y).1
  exact h4.trans ((congrArg (pmap n (ob (Hom.Kq K) ◁ φ)) h1).trans (h5.trans
    ((congrArg (pmap n _) h3).symm.trans h2.symm)))

end Lin

variable (A : Type) [CommRing A]

/-- **The homology map of an `H`-morphism as an `A`-linear map.** -/
def hHA (n : ℤ) {X Y : SymmetricSpectrum} (φ : ob (Hom.Kq X) ⟶ ob (Hom.Kq Y)) : Spec.H A n X →ₗ[A] Spec.H A n Y where
  toFun := hH (Spec.HA A) n φ
  map_add' x y := by
    unfold hH
    rw [map_add, map_add, map_add]
  map_smul' r x := by
    rw [Spec.smul_def, Spec.smul_def]
    exact hH_smul (Spec.HA A) n φ _ x

theorem hHA_apply (n : ℤ) {X Y : SymmetricSpectrum} (φ : ob (Hom.Kq X) ⟶ ob (Hom.Kq Y)) (x : Spec.H A n X) :
    hHA A n φ x = hH (Spec.HA A) n φ x := rfl

/-! ### The unit -/

/-- Three-fold composition on true groups. -/
theorem tg_comp3 (n : ℤ) {X Y Z W : SymmetricSpectrum} (f : X ⟶ Y) (g : Y ⟶ Z) (h : Z ⟶ W)
    (x : ((trueGroups n).obj X : Type)) :
    (trueGroups n).map h ((trueGroups n).map g ((trueGroups n).map f x)) = (trueGroups n).map (f ≫ g ≫ h) x := by
  rw [Functor.map_comp, Functor.map_comp]
  rfl

/-- A monoidal exchange identity, for an arbitrary monoidal category. -/
theorem unit_exchange {C : Type*} [Category C] [MonoidalCategory C] {K U : C} (l : K ⟶ K) (q : U ⟶ 𝟙_ C) :
    l ▷ U ≫ K ◁ q ≫ (ρ_ K).hom = K ◁ q ≫ (ρ_ K).hom ≫ l := by
  rw [← Category.assoc, ← whisker_exchange, Category.assoc, rightUnitor_naturality]

section Unit

variable (K : SymmetricSpectrum) [MonObj K] [IsFibrant K]

omit [IsFibrant K] in
theorem lself_point (g f : 𝟙_ SymmetricSpectrum ⟶ K) :
    f ≫ Hom.lself K g = (ρ_ (𝟙_ SymmetricSpectrum)).inv ≫ (g ⊗ₘ f) ≫ μ[K] := by
  unfold Hom.lself
  rw [leftUnitor_inv_naturality_assoc, ← unitors_inv_equal, tensorHom_def', Category.assoc]

omit [IsFibrant K] in
/-- The action of a strict class on `π₀ K` is left multiplication. -/
theorem lself_cls (g f : 𝟙_ SymmetricSpectrum ⟶ K) :
    (trueGroups 0).map (Hom.lself K g) (cls f) = cls g * cls f := by
  rw [coef_mul_strict, cls_comp_map, lself_point]
  rfl

omit [IsFibrant K] in
theorem uIso_apply (y : Hom.hom K 0 (𝟙_ SymmetricSpectrum)) :
    Hom.uIso K y = (trueGroups 0).map (ρ_ K).hom ((trueGroups 0).map (K ◁ cofRepπ.app (𝟙_ SymmetricSpectrum)) y) :=
  rfl

/-- **`uIso` is `Coef K`-linear.** -/
theorem uIso_smul (a : Coef K) (x : Hom.hom K 0 (𝟙_ SymmetricSpectrum)) :
    Hom.uIso K (Hom.smul K 0 a x) = a * Hom.uIso K x := by
  obtain ⟨g, rfl⟩ := Hom.cls_surjective K a
  obtain ⟨f, hf⟩ := Hom.cls_surjective K (Hom.uIso K x)
  rw [Hom.smul_cls_cmap, ← hf, ← lself_cls K g f, hf]
  have e : Hom.lself K g ▷ cofRep.obj (𝟙_ SymmetricSpectrum) ≫ K ◁ cofRepπ.app (𝟙_ SymmetricSpectrum) ≫ (ρ_ K).hom =
      K ◁ cofRepπ.app (𝟙_ SymmetricSpectrum) ≫ (ρ_ K).hom ≫ Hom.lself K g :=
    unit_exchange (Hom.lself K g) (cofRepπ.app (𝟙_ SymmetricSpectrum) : cofRep.obj (𝟙_ SymmetricSpectrum) ⟶ 𝟙_ _)
  calc Hom.uIso K (Hom.cmap (Hom.lself K g) 0 (𝟙_ SymmetricSpectrum) x)
      = (trueGroups 0).map (ρ_ K).hom ((trueGroups 0).map (K ◁ cofRepπ.app (𝟙_ SymmetricSpectrum))
          ((trueGroups 0).map (Hom.lself K g ▷ cofRep.obj (𝟙_ SymmetricSpectrum)) x)) := rfl
    _ = (trueGroups 0).map (Hom.lself K g ▷ cofRep.obj (𝟙_ SymmetricSpectrum) ≫
          K ◁ cofRepπ.app (𝟙_ SymmetricSpectrum) ≫ (ρ_ K).hom) x := tg_comp3 0 _ _ _ x
    _ = (trueGroups 0).map (K ◁ cofRepπ.app (𝟙_ SymmetricSpectrum) ≫ (ρ_ K).hom ≫ Hom.lself K g) x := by rw [e]
    _ = (trueGroups 0).map (Hom.lself K g) (Hom.uIso K x) := (tg_comp3 0 _ _ _ x).symm

end Unit

theorem unitHomologyEquiv_smul (r : A) (x : Spec.H A 0 (𝟙_ SymmetricSpectrum)) :
    unitHomologyEquiv A (r • x) = r * unitHomologyEquiv A x := by
  have h0 : ∀ y : Spec.H A 0 (𝟙_ SymmetricSpectrum),
      unitHomologyEquiv A y = StableAdams.EilenbergMacLanePiZero.coefficientRingEquiv A (Hom.uIso (Spec.HA A) y) := fun _ => rfl
  rw [h0, h0, Spec.smul_def, uIso_smul, map_mul, RingEquiv.apply_symm_apply]

/-- **`H₀(𝕊; A) ≃ₗ[A] A`.** -/
def unitLinEquiv : Spec.H A 0 (𝟙_ SymmetricSpectrum) ≃ₗ[A] A where
  toAddEquiv := unitHomologyEquiv A
  map_smul' r x := unitHomologyEquiv_smul A r x

/-! ### Linear sphere steps -/

/-- The actual isomorphism `[Q sph (q+1)] ≅ L ⊗ [Q sph q]`. -/
def sphStepIso (q : ℤ) : ob (Hom.Kq (sph (q + 1))) ≅ hoD.L ⊗ ob (Hom.Kq (sph q)) :=
  qsphIso (q + 1) ≪≫ hoD.θ q ≪≫ whiskerLeftIso hoD.L (qsphIso q).symm

/-- The coefficient-boundary of an isomorphism is bijective. -/
theorem hbdry_bijective_of_iso (K : SymmetricSpectrum) [MonObj K] (i : ℤ) {E' E : SymmetricSpectrum}
    (e : ob (Hom.Kq E') ≅ hoD.L ⊗ ob (Hom.Kq E)) : Function.Bijective (Hom.hbdry K i e.hom) := by
  have hb : Function.Bijective (bdryM i (ob (Hom.Kq K)) e.hom) := by
    have e2 : ob (Hom.Kq K) ◁ e.hom ≫ eM (ob (Hom.Kq K)) hoD.L (ob (Hom.Kq E)) =
        (whiskerLeftIso (ob (Hom.Kq K)) e ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (β_ _ _) _ ≪≫ α_ _ _ _).hom := by
      simp
    change Function.Bijective (fun z => σinv i _ (pmap (i + 1) (ob (Hom.Kq K) ◁ e.hom ≫
      eM (ob (Hom.Kq K)) hoD.L (ob (Hom.Kq E))) z))
    rw [e2]
    exact (σinv_bijective i _).comp (pmap_iso_bijective _ _)
  have h : Hom.hbdry K i e.hom = (hatE K i E).symm ∘ bdryM i (ob (Hom.Kq K)) e.hom ∘ hatE K (i + 1) E' := by
    funext x
    simp only [Function.comp_apply]
    rw [AddEquiv.eq_symm_apply]
    exact Hom.hat_hbdry K i e.hom x
  rw [h]
  exact (hatE K i E).symm.bijective.comp (hb.comp (hatE K (i + 1) E').bijective)

/-- **The linear sphere step** `H_{i+1}(sph (q+1); A) ≃ₗ[A] H_i(sph q; A)`, every `q : ℤ`. -/
def sphStepA (q i : ℤ) : Spec.H A (i + 1) (sph (q + 1)) ≃ₗ[A] Spec.H A i (sph q) :=
  LinearEquiv.ofBijective
    { toFun := Hom.hbdry (Spec.HA A) i (sphStepIso q).hom
      map_add' := fun x y => Hom.hbdry_add (Spec.HA A) i _ x y
      map_smul' := fun r x => by
        rw [Spec.smul_def, Spec.smul_def]
        exact Hom.hbdry_smul (Spec.HA A) i _ _ x }
    (hbdry_bijective_of_iso (Spec.HA A) i (sphStepIso q))

/-- Change of degree, linearly. -/
def degLin {i i' : ℤ} (h : i = i') (E : SymmetricSpectrum) : Spec.H A i E ≃ₗ[A] Spec.H A i' E := by
  subst h; exact LinearEquiv.refl _ _

/-- Change of sphere index, linearly. -/
def sphLin (i : ℤ) {a b : ℤ} (h : a = b) : Spec.H A i (sph a) ≃ₗ[A] Spec.H A i (sph b) := by
  subst h; exact LinearEquiv.refl _ _

/-- **The linear shift**: `H_i(sph q; A) ≃ₗ[A] H_{i-q}(sph 0; A)`, every `q : ℤ`. -/
theorem sph_linear_shift (q : ℤ) : ∀ i : ℤ, Nonempty (Spec.H A i (sph q) ≃ₗ[A] Spec.H A (i - q) (sph 0)) := by
  induction q using Int.induction_on with
  | zero => exact fun i => ⟨degLin A (by omega) _⟩
  | succ q ih =>
    intro i
    obtain ⟨e⟩ := ih (i - 1)
    exact ⟨((degLin A (by omega : i = i - 1 + 1) _).trans (sphStepA A q (i - 1))).trans (e.trans (degLin A (by omega) _))⟩
  | pred q ih =>
    intro i
    obtain ⟨e⟩ := ih (i + 1)
    exact ⟨(((sphStepA A (-(q : ℤ) - 1) i).symm.trans (sphLin A (i + 1) (by omega))).trans e).trans (degLin A (by omega) _)⟩

/-- `H_j(sph 0; A) ≃ₗ[A] H_j(𝕊; A)` along `sphereW`. -/
def sph0UnitLin (j : ℤ) : Spec.H A j (sph 0) ≃ₗ[A] Spec.H A j (𝟙_ SymmetricSpectrum) :=
  LinearEquiv.ofBijective (Spec.hmapA A j sphereW) (sph0UnitEquiv (Spec.HA A) j).bijective

/-- **`H_q(sph q; A) ≃ₗ[A] A`**, every `q : ℤ`. -/
theorem sph_linEquiv (q : ℤ) : Nonempty (Spec.H A q (sph q) ≃ₗ[A] A) := by
  obtain ⟨e⟩ := sph_linear_shift A q q
  exact ⟨((e.trans (degLin A (sub_self q) _)).trans (sph0UnitLin A 0)).trans (unitLinEquiv A)⟩

/-- Every `H_i(sph q; A)` is a finitely generated `A`-module. -/
theorem sph_homology_fg (q i : ℤ) : Module.Finite A (Spec.H A i (sph q)) := by
  by_cases h : i = q
  · subst h
    obtain ⟨e⟩ := sph_linEquiv A i
    exact Module.Finite.equiv e.symm
  · have := sph_homology_subsingleton A q i h
    have : Finite (Spec.H A i (sph q)) := Finite.of_subsingleton
    exact Module.Finite.of_finite

variable {p : ℕ}

end StableAdams.PLocalPicardGroup.InvertibleSpectra
