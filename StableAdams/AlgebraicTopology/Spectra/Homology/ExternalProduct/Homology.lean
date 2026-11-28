module

public import StableAdams.AlgebraicTopology.Spectra.Homology.ExternalProduct.CofibrantReplacement
public import StableAdams.AlgebraicTopology.Spectra.Homology.CoefficientModule
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The external product on homology with coefficients

Generic over a
monoid `K` of symmetric spectra (commutative where stated).

* `Ψ : (K ⊗ X) ⊗ (K ⊗ Y) ⟶ K ⊗ (X ⊗ Y)`, the middle interchange followed by the actual multiplication `μ`;
* **`hprod i j k h x y : H_k(QE ⊗ QF; K)`** for `x : H_i(E; K)`, `y : H_j(F; K)`: `extS`, then `Ψ`, then the inverse
  of the comparison `K ⊗ Q(QE ⊗ QF) ⟶ K ⊗ (QE ⊗ QF)` (`whiskerLeft_WOmega_of_cof_arbitrary`);
* **`hprod_add_left`**, **`hprod_add_right`**, **`hprod_natural`**;
* **`hprod_smul_left`**: `(a • x) × y = a • (x × y)`; **`hprod_smul_right`** for commutative `K`:
  `x × (a • y) = a • (x × y)`, hence the product is balanced over `Coef K`.
-/

open CategoryTheory Limits MonoidalCategory MorphismProperty HomotopicalAlgebra MonObj

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace StableAdams.AlgebraicPermutativeCategories.CoefProduct.Hom

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymStab StableAdams.ConnectiveComplexKTheory.SymStab StableAdams.ConnectiveComplexKTheory.ModStab
open StableAdams.MonoidalStableHomotopyCategory StableAdams.SectionedFibrationClassification.CWedge StableAdams.SymmetricMonoidalLocalization.CentralMonoidal
open StableAdams.SymmetricMonoidalLocalization.DerivedSymmetric StableAdams.AlgebraicPermutativeCategories.CoefProduct.Ho StableAdams.SectionedFibrationClassification.SymSp StableAdams.SectionedFibrationClassification.SymSp.ProjLevel

attribute [local instance] stableModelStructure

variable (K : SymmetricSpectrum) [MonObj K]

/-! ### Point-set monoid identities -/

/-- Left multiplication by `g` is a map of right `K`-modules. -/
theorem lmulK_mul_right (g : 𝟙_ SymmetricSpectrum ⟶ K) : lmulK K g ▷ K ≫ μ[K] = μ[K] ≫ lmulK K g := by
  unfold lmulK
  simp only [comp_whiskerRight, Category.assoc, MonObj.mul_assoc]
  rw [associator_naturality_left_assoc, ← whisker_exchange_assoc, leftUnitor_inv_whiskerRight, Category.assoc,
    Iso.inv_hom_id_assoc, ← leftUnitor_inv_naturality_assoc]

/-- The right multiplication by `g`. -/
abbrev rmulK (g : 𝟙_ SymmetricSpectrum ⟶ K) : K ⟶ K := (ρ_ K).inv ≫ K ◁ g ≫ μ[K]

theorem rmulK_mul_left (g : 𝟙_ SymmetricSpectrum ⟶ K) : K ◁ rmulK K g ≫ μ[K] = μ[K] ≫ rmulK K g := by
  unfold rmulK
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [MonObj.mul_assoc_flip, associator_inv_naturality_right_assoc, whisker_exchange_assoc,
    whiskerLeft_rightUnitor_inv, Category.assoc, Iso.hom_inv_id_assoc, ← rightUnitor_inv_naturality_assoc]

theorem lmulK_eq_rmulK [IsCommMonObj K] (g : 𝟙_ SymmetricSpectrum ⟶ K) : lmulK K g = rmulK K g := by
  unfold lmulK rmulK
  rw [← IsCommMonObj.mul_comm K, BraidedCategory.braiding_naturality_left_assoc, leftUnitor_inv_braiding_assoc,
    IsCommMonObj.mul_comm K]

theorem rmulK_comm_left [IsCommMonObj K] (g : 𝟙_ SymmetricSpectrum ⟶ K) : K ◁ lmulK K g ≫ μ[K] = μ[K] ≫ lmulK K g := by
  rw [lmulK_eq_rmulK, rmulK_mul_left]

/-! ### The interchange map -/

/-- The middle interchange followed by the actual multiplication. -/
def Ψ (X Y : SymmetricSpectrum) : (K ⊗ X) ⊗ (K ⊗ Y) ⟶ K ⊗ (X ⊗ Y) := tensorμ K X K Y ≫ μ[K] ▷ (X ⊗ Y)

theorem Ψ_natural {X Y X' Y' : SymmetricSpectrum} (a : X ⟶ X') (b : Y ⟶ Y') :
    (K ◁ a ⊗ₘ K ◁ b) ≫ Ψ K X' Y' = Ψ K X Y ≫ K ◁ (a ⊗ₘ b) := by
  unfold Ψ
  rw [← id_tensorHom K a, ← id_tensorHom K b, tensorμ_natural_assoc, id_tensorHom_id, id_tensorHom,
    whisker_exchange, Category.assoc]

theorem Ψ_gen {X Y : SymmetricSpectrum} (c₁ c₂ d : K ⟶ K) (hc : (c₁ ⊗ₘ c₂) ≫ μ[K] = μ[K] ≫ d) :
    (c₁ ▷ X ⊗ₘ c₂ ▷ Y) ≫ Ψ K X Y = Ψ K X Y ≫ d ▷ (X ⊗ Y) := by
  unfold Ψ
  rw [← tensorHom_id c₁ X, ← tensorHom_id c₂ Y, tensorμ_natural_assoc, id_tensorHom_id, tensorHom_id,
    ← comp_whiskerRight, hc, comp_whiskerRight, Category.assoc]

theorem Ψ_left {X Y : SymmetricSpectrum} (c : K ⟶ K) (hc : c ▷ K ≫ μ[K] = μ[K] ≫ c) :
    (c ▷ X ⊗ₘ 𝟙 (K ⊗ Y)) ≫ Ψ K X Y = Ψ K X Y ≫ c ▷ (X ⊗ Y) := by
  have e := Ψ_gen K (X := X) (Y := Y) c (𝟙 K) c (by rw [tensorHom_id]; exact hc)
  rwa [id_whiskerRight] at e

theorem Ψ_right {X Y : SymmetricSpectrum} (c : K ⟶ K) (hc : K ◁ c ≫ μ[K] = μ[K] ≫ c) :
    (𝟙 (K ⊗ X) ⊗ₘ c ▷ Y) ≫ Ψ K X Y = Ψ K X Y ≫ c ▷ (X ⊗ Y) := by
  have e := Ψ_gen K (X := X) (Y := Y) (𝟙 K) c c (by rw [id_tensorHom]; exact hc)
  rwa [id_whiskerRight] at e

/-! ### The product -/

/-- The derived smash `QE ⊗ QF`. -/
abbrev EF (E F : SymmetricSpectrum) : SymmetricSpectrum := cofRep.obj E ⊗ cofRep.obj F

/-- `H_k(QE ⊗ QF; K) ≃+ π_k(K ⊗ (QE ⊗ QF))` along `K ◁ q`. -/
def wq (k : ℤ) (E F : SymmetricSpectrum) : hom K k (EF E F) ≃+ ((trueGroups k).obj (K ⊗ EF E F) : Type) :=
  AddEquiv.ofBijective ((trueGroups k).map (K ◁ cofRepπ.app (EF E F))).hom
    (trueGroups_bij _ (whiskerLeft_WOmega_of_cof_arbitrary K (cofRep_cofibrant _)
      (isCof_tensor (cofRep_cofibrant E) (cofRep_cofibrant F)) _
      (q_WOmega _)) k)

omit [MonObj K] in
theorem wq_apply (k : ℤ) (E F : SymmetricSpectrum) (z : hom K k (EF E F)) :
    wq K k E F z = (trueGroups k).map (K ◁ cofRepπ.app (EF E F)) z := rfl

/-- **The external product on homology** `H_i(E; K) × H_j(F; K) → H_{i+j}(QE ⊗ QF; K)`. -/
def hprod (i j k : ℤ) (h : i + j = k) {E F : SymmetricSpectrum} (x : hom K i E) (y : hom K j F) : hom K k (EF E F) :=
  (wq K k E F).symm ((trueGroups k).map (Ψ K _ _) (extS i j k h x y))

theorem wq_hprod (i j k : ℤ) (h : i + j = k) {E F : SymmetricSpectrum} (x : hom K i E) (y : hom K j F) :
    (trueGroups k).map (K ◁ cofRepπ.app (EF E F)) (hprod K i j k h x y) =
      (trueGroups k).map (Ψ K _ _) (extS i j k h x y) :=
  (wq K k E F).apply_symm_apply _

theorem hprod_add_left (i j k : ℤ) (h : i + j = k) {E F : SymmetricSpectrum} (x x' : hom K i E) (y : hom K j F) :
    hprod K i j k h (x + x') y = hprod K i j k h x y + hprod K i j k h x' y := by
  unfold hprod
  rw [extS_add_left, map_add, map_add]

theorem hprod_add_right (i j k : ℤ) (h : i + j = k) {E F : SymmetricSpectrum} (x : hom K i E) (y y' : hom K j F) :
    hprod K i j k h x (y + y') = hprod K i j k h x y + hprod K i j k h x y' := by
  unfold hprod
  rw [extS_add_right, map_add, map_add]

omit [MonObj K] in
/-- Two-step maps on true groups agree when the composites agree. -/
theorem tg_sq (k : ℤ) {A B B' C : SymmetricSpectrum} (f : A ⟶ B) (g : B ⟶ C) (f' : A ⟶ B') (g' : B' ⟶ C)
    (hsq : f ≫ g = f' ≫ g') (z : ((trueGroups k).obj A : Type)) :
    (trueGroups k).map g ((trueGroups k).map f z) = (trueGroups k).map g' ((trueGroups k).map f' z) := by
  rw [tg_comp, tg_comp, hsq]

omit [MonObj K] in
theorem q_whisker (k : ℤ) {X Y : SymmetricSpectrum} (φ : X ⟶ Y) (z : ((trueGroups k).obj (K ⊗ cofRep.obj X) : Type)) :
    (trueGroups k).map (K ◁ cofRepπ.app Y) ((trueGroups k).map (K ◁ cofRep.map φ) z) =
      (trueGroups k).map (K ◁ φ) ((trueGroups k).map (K ◁ cofRepπ.app X) z) := by
  refine tg_sq k _ _ _ _ ?_ z
  rw [← MonoidalCategory.whiskerLeft_comp, ← MonoidalCategory.whiskerLeft_comp, cofRepπ.naturality]
  rfl

/-- **Naturality of the external product.** -/
theorem hprod_natural (i j k : ℤ) (h : i + j = k) {E F E' F' : SymmetricSpectrum} (f : E ⟶ E') (g : F ⟶ F')
    (x : hom K i E) (y : hom K j F) :
    hprod K i j k h (hmapAdd K i f x) (hmapAdd K j g y) =
      hmapAdd K k (cofRep.map f ⊗ₘ cofRep.map g) (hprod K i j k h x y) := by
  apply (wq K k E' F').injective
  rw [wq_apply, wq_apply]
  change _ = (trueGroups k).map (K ◁ cofRepπ.app _) ((trueGroups k).map (K ◁ cofRep.map _) _)
  rw [q_whisker, wq_hprod, wq_hprod]
  change (trueGroups k).map (Ψ K _ _) (extS i j k h ((trueGroups i).map (K ◁ cofRep.map f) x)
    ((trueGroups j).map (K ◁ cofRep.map g) y)) = _
  rw [extS_natural, tg_comp, tg_comp, Ψ_natural]

theorem extS_left (i j k : ℤ) (h : i + j = k) {M N M' : SymmetricSpectrum} (f : M ⟶ M')
    (x : ((trueGroups i).obj M : Type)) (y : ((trueGroups j).obj N : Type)) :
    extS i j k h ((trueGroups i).map f x) y = (trueGroups k).map (f ⊗ₘ 𝟙 N) (extS i j k h x y) := by
  have e := extS_natural i j k h f (𝟙 N) x y
  rwa [CategoryTheory.Functor.map_id, ConcreteCategory.id_apply] at e

theorem extS_right (i j k : ℤ) (h : i + j = k) {M N N' : SymmetricSpectrum} (g : N ⟶ N')
    (x : ((trueGroups i).obj M : Type)) (y : ((trueGroups j).obj N : Type)) :
    extS i j k h x ((trueGroups j).map g y) = (trueGroups k).map (𝟙 M ⊗ₘ g) (extS i j k h x y) := by
  have e := extS_natural i j k h (𝟙 M) g x y
  rwa [CategoryTheory.Functor.map_id, ConcreteCategory.id_apply] at e

omit [MonObj K] in
theorem lmul_wq (k : ℤ) {E F : SymmetricSpectrum} (c : K ⟶ K) (z : hom K k (EF E F)) :
    (trueGroups k).map (K ◁ cofRepπ.app (EF E F)) ((trueGroups k).map (c ▷ cofRep.obj (EF E F)) z) =
      (trueGroups k).map (c ▷ EF E F) ((trueGroups k).map (K ◁ cofRepπ.app (EF E F)) z) :=
  tg_sq k _ _ _ _ (whisker_exchange _ _).symm z

/-- **Left linearity for strict coefficients.** -/
theorem hprod_cls_left (i j k : ℤ) (h : i + j = k) {E F : SymmetricSpectrum} (g : 𝟙_ SymmetricSpectrum ⟶ K)
    (x : hom K i E) (y : hom K j F) :
    hprod K i j k h (smul K i (cls g) x) y = smul K k (cls g) (hprod K i j k h x y) := by
  rw [smul_cls, smul_cls]
  apply (wq K k E F).injective
  rw [wq_apply, wq_apply]
  change _ = (trueGroups k).map (K ◁ cofRepπ.app _) ((trueGroups k).map (lmulK K g ▷ cofRep.obj (EF E F)) _)
  rw [lmul_wq, wq_hprod, wq_hprod]
  change (trueGroups k).map (Ψ K _ _) (extS i j k h ((trueGroups i).map (lmulK K g ▷ cofRep.obj E) x) y) = _
  rw [extS_left, tg_comp, tg_comp, Ψ_left K _ (lmulK_mul_right K g)]

/-- **Right linearity for strict coefficients**, `K` commutative. -/
theorem hprod_cls_right [IsCommMonObj K] (i j k : ℤ) (h : i + j = k) {E F : SymmetricSpectrum}
    (g : 𝟙_ SymmetricSpectrum ⟶ K) (x : hom K i E) (y : hom K j F) :
    hprod K i j k h x (smul K j (cls g) y) = smul K k (cls g) (hprod K i j k h x y) := by
  rw [smul_cls, smul_cls]
  apply (wq K k E F).injective
  rw [wq_apply, wq_apply]
  change _ = (trueGroups k).map (K ◁ cofRepπ.app _) ((trueGroups k).map (lmulK K g ▷ cofRep.obj (EF E F)) _)
  rw [lmul_wq, wq_hprod, wq_hprod]
  change (trueGroups k).map (Ψ K _ _) (extS i j k h x ((trueGroups j).map (lmulK K g ▷ cofRep.obj F) y)) = _
  rw [extS_right, tg_comp, tg_comp, Ψ_right K _ (rmulK_comm_left K g)]

theorem hprod_smul_left [IsFibrant K] (i j k : ℤ) (h : i + j = k) {E F : SymmetricSpectrum} (a : Coef K)
    (x : hom K i E) (y : hom K j F) :
    hprod K i j k h (smul K i a x) y = smul K k a (hprod K i j k h x y) := by
  obtain ⟨g, rfl⟩ := cls_surjective K a
  exact hprod_cls_left K i j k h g x y

theorem hprod_smul_right [IsFibrant K] [IsCommMonObj K] (i j k : ℤ) (h : i + j = k) {E F : SymmetricSpectrum}
    (a : Coef K) (x : hom K i E) (y : hom K j F) :
    hprod K i j k h x (smul K j a y) = smul K k a (hprod K i j k h x y) := by
  obtain ⟨g, rfl⟩ := cls_surjective K a
  exact hprod_cls_right K i j k h g x y

end StableAdams.AlgebraicPermutativeCategories.CoefProduct.Hom
