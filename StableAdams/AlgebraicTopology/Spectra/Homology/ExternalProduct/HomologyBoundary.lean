module

public import StableAdams.AlgebraicTopology.Spectra.Homology.ExternalProduct.Boundary
public import StableAdams.AlgebraicTopology.Spectra.Homology.ExternalProduct.Homology
import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.Monoidal.Flat
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The homology product in `H`, and its first-variable boundary formula

Generic over a
monoid `K` of symmetric spectra.

* `liftC`, **`toHq_lift`**, **`extS_classes`**: `extS` of the images of `H`-classes of cofibrant spectra is the image
  of `ext` (no lifts left in the formula);
* `mt`, a strict lift `QK ⊗ QK ⟶ QK` of the actual `(q ⊗ q) ≫ μ`, and `mH = μ ≫ [mt]` in `H`;
* `hat : H_i(E;K) ≃ π_i([QK] ⊗ [QE])` and `clsT : π_k([QK] ⊗ ([QE] ⊗ [QF])) → π_k(K ⊗ (QE ⊗ QF))`;
* **`hprod_eq`**: `wq (x × y) = clsT (ΨH mH (hat x × hat y))` — the point-set product is the `H`-level
  product of the multiplication `mH`;
* consequently the `H`-level boundary formula holds for the actual homology product
  (**`hprod_bdry`**); `hdesusp` is the homology suspension map `H_{i+1}(ΣE; K) → H_i(E; K)`.
-/

open CategoryTheory Limits MonoidalCategory MorphismProperty HomotopicalAlgebra MonObj

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace StableAdams.AlgebraicPermutativeCategories.CoefProduct.Hom

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymStab StableAdams.ConnectiveComplexKTheory.SymStab StableAdams.ConnectiveComplexKTheory.ModStab
open StableAdams.MonoidalStableHomotopyCategory StableAdams.SectionedFibrationClassification.CWedge StableAdams.SymmetricMonoidalLocalization.CentralMonoidal
open StableAdams.SymmetricMonoidalLocalization.DerivedSymmetric StableAdams.AlgebraicPermutativeCategories.CoefProduct.Ho StableAdams.SectionedFibrationClassification.SymSp StableAdams.SectionedFibrationClassification.SymSp.ProjLevel

attribute [local instance] stableModelStructure

/-- The localization functor to `H` is braided (Mathlib's localized braided structure). -/
instance cofHoBraided : cofibrantToMonoidalHo.Braided :=
  inferInstanceAs (Localization.Monoidal.toMonoidalCategory cofStableW.Q cofStableW (Iso.refl _)).Braided

/-- **Strict lifts from a cofibrant spectrum along `q`.** -/
theorem liftC (A : CofSp) {M : SymmetricSpectrum} (a : A.obj ⟶ M) :
    ∃ ℓ : A.obj ⟶ cofRep.obj M, ℓ ≫ cofRepπ.app M = a := by
  have hc : genI.rlp.llp (initial.to A.obj) := A.property
  have := hc _ (cofRepπ_rlp M)
  have sq : CommSq (initial.to (cofRep.obj M)) (initial.to A.obj) (cofRepπ.app M) a := ⟨initial.hom_ext _ _⟩
  exact ⟨sq.lift, sq.fac_right⟩

set_option backward.isDefEq.respectTransparency true in
theorem cofHom_hom {X Y : CofSp} (f : X.obj ⟶ Y.obj) : (cofHom f).hom = f :=
  (ObjectProperty.fullyFaithfulι IsCof).map_preimage f

/-- `toHq` of the image of an `H`-class of a cofibrant spectrum. -/
theorem toHq_lift (i : ℤ) (A : CofSp) {M : SymmetricSpectrum} (a : A.obj ⟶ M) (ℓ : A.obj ⟶ cofRep.obj M)
    (hℓ : ℓ ≫ cofRepπ.app M = a) (w : piH i (ob A)) :
    toHq i ((trueGroups i).map a (Φ0 i A w)) = pmap i (cofibrantToMonoidalHo.map (cofHom (X := A) (Y := Kq M) ℓ)) w := by
  unfold toHq
  rw [AddEquiv.symm_apply_eq, AddEquiv.symm_apply_eq, Φ0_natural, cofHom_hom]
  change _ = (trueGroups i).map (cofRepπ.app M) ((trueGroups i).map ℓ _)
  rw [tg_comp, hℓ]
  rfl

/-- **`extS` of images of `H`-classes.** -/
theorem extS_classes (i j k : ℤ) (h : i + j = k) (A B : CofSp) {M N : SymmetricSpectrum} (a : A.obj ⟶ M)
    (b : B.obj ⟶ N) (w : piH i (ob A)) (v : piH j (ob B)) :
    extS i j k h ((trueGroups i).map a (Φ0 i A w)) ((trueGroups j).map b (Φ0 j B v)) =
      (trueGroups k).map (a ⊗ₘ b) (Φ0 k (A ⊗ B) (pmap k (μI A B).hom (ext i j k h w v))) := by
  obtain ⟨ℓa, ha⟩ := liftC A a
  obtain ⟨ℓb, hb⟩ := liftC B b
  unfold extS
  rw [toHq_lift i A a ℓa ha, toHq_lift j B b ℓb hb, ext_natural, ← pmap_comp, μI_natural, pmap_comp, Φ0_natural]
  refine (tg_comp k _ _ _).trans (congrArg (fun f => (trueGroups k).map f _) ?_)
  change ((cofHom (X := A) (Y := Kq M) ℓa).hom ⊗ₘ (cofHom (X := B) (Y := Kq N) ℓb).hom) ≫ _ = _
  rw [cofHom_hom, cofHom_hom, MonoidalCategory.tensorHom_comp_tensorHom, ha, hb]

/-! ### The multiplication in `H` -/

variable (K : SymmetricSpectrum) [MonObj K]

/-- `QE ⊗ QF` as a cofibrant spectrum. -/
abbrev EFc (E F : SymmetricSpectrum) : CofSp := Kq E ⊗ Kq F

theorem mt_exists : ∃ m : (Kq K ⊗ Kq K).obj ⟶ cofRep.obj K,
    m ≫ cofRepπ.app K = (cofRepπ.app K ⊗ₘ cofRepπ.app K) ≫ μ[K] := liftC _ _

/-- A strict lift `QK ⊗ QK ⟶ QK` of the actual multiplication `(q ⊗ q) ≫ μ`. -/
def mt : (Kq K ⊗ Kq K).obj ⟶ cofRep.obj K := Classical.choose (mt_exists K)

theorem mt_spec : mt K ≫ cofRepπ.app K = (cofRepπ.app K ⊗ₘ cofRepπ.app K) ≫ μ[K] :=
  Classical.choose_spec (mt_exists K)

/-- **The multiplication of `[QK]` in `H`** induced by the actual `μ`. -/
def mH : ob (Kq K) ⊗ ob (Kq K) ⟶ ob (Kq K) :=
  (μI _ _).hom ≫ cofibrantToMonoidalHo.map (cofHom (X := Kq K ⊗ Kq K) (Y := Kq K) (mt K))

/-- The class of a homology element in `π_i([QK] ⊗ [QE])`. -/
def hat (i : ℤ) {E : SymmetricSpectrum} (x : hom K i E) : piH i (ob (Kq K) ⊗ ob (Kq E)) :=
  pmap i (μI _ _).inv (toH K i x)

theorem toH_hat (i : ℤ) {E : SymmetricSpectrum} (x : hom K i E) : toH K i x = pmap i (μI _ _).hom (hat K i x) := by
  unfold hat
  rw [← pmap_comp, Iso.inv_hom_id, pmap_id]

theorem toH_spec (i : ℤ) {E : SymmetricSpectrum} (x : hom K i E) :
    sc K i E (Φ0 i (CE K E) (toH K i x)) = x := by
  unfold toH
  rw [AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]

/-- The image of a class of `π_k([QK] ⊗ ([QE] ⊗ [QF]))` in `π_k(K ⊗ (QE ⊗ QF))`. -/
def clsT (k : ℤ) (E F : SymmetricSpectrum) (w : piH k (ob (Kq K) ⊗ (ob (Kq E) ⊗ ob (Kq F)))) :
    ((trueGroups k).obj (K ⊗ EF E F) : Type) :=
  (trueGroups k).map (cofRepπ.app K ▷ EF E F)
    (Φ0 k (Kq K ⊗ EFc E F) (pmap k (ob (Kq K) ◁ (μI (Kq E) (Kq F)).hom ≫ (μI (Kq K) (EFc E F)).hom) w))

omit [MonObj K] in
theorem point_gen {A : SymmetricSpectrum} [MonObj K] (p : A ⟶ K) (X Y : SymmetricSpectrum) :
    (p ▷ X ⊗ₘ p ▷ Y) ≫ Ψ K X Y = tensorμ A X A Y ≫ ((p ⊗ₘ p) ≫ μ[K]) ▷ (X ⊗ Y) := by
  unfold Ψ
  rw [← tensorHom_id p X, ← tensorHom_id p Y, tensorμ_natural_assoc, id_tensorHom_id, tensorHom_id,
    ← comp_whiskerRight]

theorem point_prod (E F : SymmetricSpectrum) :
    (cofRepπ.app K ▷ cofRep.obj E ⊗ₘ cofRepπ.app K ▷ cofRep.obj F) ≫ Ψ K (cofRep.obj E) (cofRep.obj F) =
      (tensorμ (cofRep.obj K) (cofRep.obj E) (cofRep.obj K) (cofRep.obj F) ≫ mt K ▷ EF E F) ≫
        cofRepπ.app K ▷ EF E F := by
  rw [point_gen K (cofRepπ.app K), ← mt_spec, comp_whiskerRight, Category.assoc]

set_option backward.isDefEq.respectTransparency true in
theorem point_hom (E F : SymmetricSpectrum) :
    (tensorμ (Kq K) (Kq E) (Kq K) (Kq F) ≫ cofHom (X := Kq K ⊗ Kq K) (Y := Kq K) (mt K) ▷ EFc E F).hom =
      (tensorμ (cofRep.obj K) (cofRep.obj E) (cofRep.obj K) (cofRep.obj F) ≫ mt K ▷ EF E F :
        (cofRep.obj K ⊗ cofRep.obj E) ⊗ (cofRep.obj K ⊗ cofRep.obj F) ⟶ cofRep.obj K ⊗ EF E F) := by
  have h3 : (cofHom (X := Kq K ⊗ Kq K) (Y := Kq K) (mt K)).hom = mt K := cofHom_hom _
  have hb : (β_ (Kq E) (Kq K)).hom.hom = (β_ (cofRep.obj E) (cofRep.obj K)).hom := rfl
  simp [tensorμ, h3, hb]

/-- The `H`-level identity behind the comparison. -/
theorem H_prod (E F : SymmetricSpectrum) :
    ((μI (Kq K) (Kq E)).hom ⊗ₘ (μI (Kq K) (Kq F)).hom) ≫ (μI (Kq K ⊗ Kq E) (Kq K ⊗ Kq F)).hom ≫
      cofibrantToMonoidalHo.map (tensorμ (Kq K) (Kq E) (Kq K) (Kq F) ≫
        cofHom (X := Kq K ⊗ Kq K) (Y := Kq K) (mt K) ▷ EFc E F) =
      ΨH (mH K) (ob (Kq E)) (ob (Kq F)) ≫ ob (Kq K) ◁ (μI (Kq E) (Kq F)).hom ≫ (μI (Kq K) (EFc E F)).hom := by
  simp only [Functor.Monoidal.μIso_hom, Functor.map_comp]
  rw [← tensorμ_comp_μ_tensorHom_μ_comp_μ_assoc, ← Functor.LaxMonoidal.μ_natural_left, ← tensorHom_id,
    MonoidalCategory.tensorHom_comp_tensorHom_assoc, Category.comp_id]
  unfold ΨH mH
  rw [Functor.Monoidal.μIso_hom, MonoidalCategory.tensorHom_def]
  simp only [Category.assoc]

theorem toH_spec' (i : ℤ) {E : SymmetricSpectrum} (x : hom K i E) :
    (trueGroups i).map (cofRepπ.app K ▷ cofRep.obj E) (Φ0 i (CE K E) (toH K i x)) = x := toH_spec K i x

set_option maxHeartbeats 400000 in
/-- **The point-set homology product is the `H`-level product of the actual multiplication.** -/
theorem hprod_eq (i j k : ℤ) (h : i + j = k) {E F : SymmetricSpectrum} (x : hom K i E) (y : hom K j F) :
    wq K k E F (hprod K i j k h x y) =
      clsT K k E F (pmap k (ΨH (mH K) (ob (Kq E)) (ob (Kq F))) (ext i j k h (hat K i x) (hat K j y))) := by
  rw [wq_apply, wq_hprod]
  have e1 : extS i j k h x y = extS i j k h
      ((trueGroups i).map (cofRepπ.app K ▷ cofRep.obj E) (Φ0 i (CE K E) (toH K i x)))
      ((trueGroups j).map (cofRepπ.app K ▷ cofRep.obj F) (Φ0 j (CE K F) (toH K j y))) := by
    rw [toH_spec', toH_spec']
  rw [e1]
  refine (congrArg _ (extS_classes i j k h (CE K E) (CE K F) _ _ _ _)).trans ?_
  rw [toH_hat, toH_hat, ext_natural, ← pmap_comp]
  unfold clsT
  rw [← pmap_comp, ← H_prod, pmap_comp k ((μI (Kq K) (Kq E)).hom ⊗ₘ (μI (Kq K) (Kq F)).hom),
    pmap_comp k ((μI (Kq K) (Kq E)).hom ⊗ₘ (μI (Kq K) (Kq F)).hom), pmap_comp k (μI (Kq K ⊗ Kq E) (Kq K ⊗ Kq F)).hom]
  generalize pmap k (μI (Kq K ⊗ Kq E) (Kq K ⊗ Kq F)).hom _ = u
  rw [Φ0_natural, point_hom]
  have hsq := point_prod K E F
  dsimp only [CE, EF, EFc, ObjectProperty.tensorObj_obj] at hsq ⊢
  exact tg_sq k _ _ _ _ hsq _

/-! ### Boundary and shift on homology -/

theorem hat_bijective (i : ℤ) (E : SymmetricSpectrum) : Function.Bijective (hat K i (E := E)) := by
  have h1 : Function.Bijective (toH K i (E := E)) :=
    ((sc K i E).symm.trans (Φ0 i (CE K E)).symm).bijective
  exact (pmap_iso_bijective i (μI (Kq K) (Kq E)).symm).comp h1

/-- The inverse of `hat`. -/
def hatInv (i : ℤ) (E : SymmetricSpectrum) : piH i (ob (Kq K) ⊗ ob (Kq E)) → hom K i E :=
  Function.surjInv (hat_bijective K i E).2

theorem hat_hatInv (i : ℤ) {E : SymmetricSpectrum} (w : piH i (ob (Kq K) ⊗ ob (Kq E))) :
    hat K i (hatInv K i E w) = w := Function.surjInv_eq _ w

omit [MonObj K] in
theorem clsT_bijective (k : ℤ) (E F : SymmetricSpectrum) : Function.Bijective (clsT K k E F) := by
  have hq : WOmega (cofRepπ.app K ▷ EF E F) :=
    whiskerRight_WOmega_of_cof' (isCof_tensor (cofRep_cofibrant E) (cofRep_cofibrant F)) _ (q_WOmega K)
  have e : ob (Kq K) ◁ (μI (Kq E) (Kq F)).hom ≫ (μI (Kq K) (EFc E F)).hom =
      (whiskerLeftIso (ob (Kq K)) (μI (Kq E) (Kq F)) ≪≫ μI (Kq K) (EFc E F)).hom := rfl
  delta clsT
  rw [e]
  exact (trueGroups_bij _ hq k).comp ((Φ0 k _).bijective.comp (pmap_iso_bijective _ _))

/-- The inverse of `clsT`. -/
def clsTInv (k : ℤ) (E F : SymmetricSpectrum) : ((trueGroups k).obj (K ⊗ EF E F) : Type) →
    piH k (ob (Kq K) ⊗ (ob (Kq E) ⊗ ob (Kq F))) :=
  Function.surjInv (clsT_bijective K k E F).2

theorem clsT_clsTInv (k : ℤ) {E F : SymmetricSpectrum} (z : ((trueGroups k).obj (K ⊗ EF E F) : Type)) :
    clsT K k E F (clsTInv K k E F z) = z := Function.surjInv_eq _ z

theorem clsTInv_clsT (k : ℤ) {E F : SymmetricSpectrum} (w : piH k (ob (Kq K) ⊗ (ob (Kq E) ⊗ ob (Kq F)))) :
    clsTInv K k E F (clsT K k E F w) = w := Function.leftInverse_surjInv (clsT_bijective K k E F) w

/-- **The homology boundary** of a boundary map `δ : [QE'] ⟶ L ⊗ [QE]` in `H` (left suspension):
`H_{i+1}(E'; K) → H_i(E; K)`. -/
def hbdry (i : ℤ) {E' E : SymmetricSpectrum} (δ : ob (Kq E') ⟶ hoD.L ⊗ ob (Kq E)) (x : hom K (i + 1) E') : hom K i E :=
  hatInv K i E (bdryM i (ob (Kq K)) δ (hat K (i + 1) x))

theorem hat_hbdry (i : ℤ) {E' E : SymmetricSpectrum} (δ : ob (Kq E') ⟶ hoD.L ⊗ ob (Kq E)) (x : hom K (i + 1) E') :
    hat K i (hbdry K i δ x) = bdryM i (ob (Kq K)) δ (hat K (i + 1) x) := hat_hatInv K i _

/-- **The first-variable cofiber-boundary formula for the homology product**:
`∂(x × y) = (∂x) × y`, the boundary of `E' ∧ F` being `δ ▷ [QF] ≫ α` (no sign in the first variable). -/
theorem hprod_bdry (i j : ℤ) {E' E F : SymmetricSpectrum} (δ : ob (Kq E') ⟶ hoD.L ⊗ ob (Kq E))
    (x : hom K (i + 1) E') (y : hom K j F) :
    wq K (i + j) E F (hprod K i j (i + j) rfl (hbdry K i δ x) y) =
      clsT K (i + j) E F (bdryM (i + j) (ob (Kq K)) (δ ▷ ob (Kq F) ≫ (α_ hoD.L (ob (Kq E)) (ob (Kq F))).hom)
        (clsTInv K (i + j + 1) E' F (wq K (i + j + 1) E' F (hprod K (i + 1) j (i + j + 1) (by omega) x y)))) := by
  rw [hprod_eq, hprod_eq, clsTInv_clsT, bdryM_prod, hat_hbdry]

/-- The suspension `F₀S¹ ⊗ QE`. -/
abbrev susp (E : SymmetricSpectrum) : SymmetricSpectrum := (Fc 0 (sphK 1 (𝟙_ PointedSSet.{0}))).obj ⊗ cofRep.obj E

/-- `[Q(ΣE)] ≅ L ⊗ [QE]` in `H`. -/
def suspIso (E : SymmetricSpectrum) : ob (Kq (susp E)) ≅ hoD.L ⊗ ob (Kq E) :=
  isoOfW (X := Kq (susp E)) (Y := Fc 0 (sphK 1 (𝟙_ PointedSSet.{0})) ⊗ Kq E) (cofRepπ.app (susp E)) (q_WOmega _) ≪≫
    (μI _ _).symm

/-- **The homology suspension isomorphism** `H_{i+1}(ΣE; K) → H_i(E; K)`. -/
abbrev hdesusp (i : ℤ) (E : SymmetricSpectrum) : hom K (i + 1) (susp E) → hom K i E := hbdry K i (suspIso E).hom

end StableAdams.AlgebraicPermutativeCategories.CoefProduct.Hom
