module

public import StableAdams.AlgebraicTopology.Spectra.Homology.Basic
import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.Monoidal.MonoidAxiom
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The coefficient-module structure of homology and linearity of induced maps

Generic over a
monoid `K` of symmetric spectra that is fibrant (every coefficient class is strict).

* `lmulK g = λ⁻¹ ≫ g ▷ K ≫ μ`, **`lmulK_one`** (`= 𝟙`), **`lmulK_mul`** (the strict product of
  `coef_mul_strict` acts as the composite);
* **`cls_surjective`**: every `a ∈ π₀ K` is `[g]` for a strict `g : 𝟙 ⟶ K`;
* **`homModule`**: `Module (Coef K) (H_i(E; K))` with the action `Hom.smul` (through the external product and the
  actual `μ`); `smul_add` and `one_smul`, `mul_smul` by `smul_cls`, `add_smul` by the biadditivity `ext_add_left`;
* **`hmap f : H_i(E) →ₗ[Coef K] H_i(F)`**, `π_i(K ◁ Qf)`, linear for every map `f : E ⟶ F`.
-/

open CategoryTheory Limits MonoidalCategory MorphismProperty HomotopicalAlgebra MonObj

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace StableAdams.AlgebraicPermutativeCategories.CoefProduct.Hom

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymStab StableAdams.ConnectiveComplexKTheory.SymStab StableAdams.ConnectiveComplexKTheory.ModStab
open StableAdams.MonoidalStableHomotopyCategory StableAdams.SectionedFibrationClassification.CWedge StableAdams.AlgebraicPermutativeCategories.CoefProduct.Ho

attribute [local instance] stableModelStructure

variable (K : SymmetricSpectrum) [MonObj K]

/-- The point-set left multiplication by `g`. -/
abbrev lmulK (g : 𝟙_ SymmetricSpectrum ⟶ K) : K ⟶ K := (λ_ K).inv ≫ g ▷ K ≫ μ[K]

theorem lmulK_one : lmulK K η[K] = 𝟙 K := by
  simp [lmulK, MonObj.one_mul]

theorem lmulK_mul (g f : 𝟙_ SymmetricSpectrum ⟶ K) :
    lmulK K ((ρ_ (𝟙_ SymmetricSpectrum)).inv ≫ (g ⊗ₘ f) ≫ μ[K]) = lmulK K f ≫ lmulK K g := by
  have hA : (g ⊗ₘ f) ▷ K ≫ (α_ K K K).hom = (α_ _ _ K).hom ≫ (g ⊗ₘ f ▷ K) := by
    rw [← tensorHom_id, associator_naturality, tensorHom_id]
  have hC : (g ⊗ₘ f ▷ K) ≫ K ◁ μ[K] = g ⊗ₘ (f ▷ K ≫ μ[K]) := by
    rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.comp_id]
  unfold lmulK
  rw [comp_whiskerRight, comp_whiskerRight]
  simp only [Category.assoc]
  rw [MonObj.mul_assoc, reassoc_of% hA, reassoc_of% hC, ← Category.assoc ((ρ_ (𝟙_ SymmetricSpectrum)).inv ▷ K),
    triangle_assoc_comp_right_inv, tensorHom_def']
  simp only [Category.assoc]
  rw [← MonoidalCategory.whiskerLeft_comp_assoc]
  rw [← leftUnitor_inv_naturality_assoc]
  simp only [Category.assoc]

/-- **Every coefficient class is strict** when `K` is fibrant. -/
theorem cls_surjective [IsFibrant K] (a : Coef K) : ∃ g : 𝟙_ SymmetricSpectrum ⟶ K, cls g = a := by
  obtain ⟨φ, rfl⟩ := (sphereHomEquivTrue0 K).surjective a
  have : IsCofibrant (𝟙_ SymmetricSpectrum) := stable_monoidal_model.{0}.1.2
  obtain ⟨g, hg⟩ := map_surjective_of_isLocalization LS (𝟙_ SymmetricSpectrum) K φ
  exact ⟨g, by rw [cls, hg]⟩

theorem toH0_add (a b : Coef K) : toH0 K (a + b) = toH0 K a + toH0 K b := by
  simp [toH0, map_add]

set_option maxHeartbeats 1600000 in
theorem smul_add_left (i : ℤ) {E : SymmetricSpectrum} (a b : Coef K) (x : hom K i E) :
    smul K i (a + b) x = smul K i a x + smul K i b x := by
  have h := ext_add_left 0 i i (by omega) (Kq K) (CE K E) (toH0 K a) (toH0 K b) (toH K i x)
  unfold smul
  rw [toH0_add, h, map_add, map_add, map_add]

theorem smul_add_right [IsFibrant K] (i : ℤ) {E : SymmetricSpectrum} (a : Coef K) (x y : hom K i E) :
    smul K i a (x + y) = smul K i a x + smul K i a y := by
  obtain ⟨g, rfl⟩ := cls_surjective K a
  rw [smul_cls, smul_cls, smul_cls, map_add]

theorem one_smul' (i : ℤ) {E : SymmetricSpectrum} (x : hom K i E) : smul K i 1 x = x := by
  have h1 : (1 : Coef K) = cls η[K] := rfl
  rw [h1, smul_cls]
  change (trueGroups i).map (lmulK K η[K] ▷ cofRep.obj E) x = x
  rw [lmulK_one, id_whiskerRight, CategoryTheory.Functor.map_id]
  rfl

theorem mul_smul' [IsFibrant K] (i : ℤ) {E : SymmetricSpectrum} (a b : Coef K) (x : hom K i E) :
    smul K i (a * b) x = smul K i a (smul K i b x) := by
  obtain ⟨g, rfl⟩ := cls_surjective K a
  obtain ⟨f, rfl⟩ := cls_surjective K b
  rw [coef_mul_strict, smul_cls, smul_cls, smul_cls]
  change (trueGroups i).map (lmulK K _ ▷ cofRep.obj E) x =
    (trueGroups i).map (lmulK K g ▷ cofRep.obj E) ((trueGroups i).map (lmulK K f ▷ cofRep.obj E) x)
  rw [lmulK_mul, comp_whiskerRight, tg_comp]

/-- **The coefficient-module structure of homology.** -/
@[instance_reducible]
def homModule [IsFibrant K] (i : ℤ) (E : SymmetricSpectrum) : Module (Coef K) (hom K i E) where
  smul a x := smul K i a x
  one_smul x := one_smul' K i x
  mul_smul a b x := mul_smul' K i a b x
  smul_zero a := by
    have h := smul_add_right K i a (0 : hom K i E) 0
    rw [add_zero] at h
    exact (add_eq_left.1 h.symm)
  smul_add a x y := smul_add_right K i a x y
  add_smul a b x := smul_add_left K i a b x
  zero_smul x := by
    have h := smul_add_left K i (0 : Coef K) 0 x
    rw [add_zero] at h
    exact (add_eq_left.1 h.symm)

/-- The map induced on homology by a map of spectra. -/
def hmapAdd (i : ℤ) {E F : SymmetricSpectrum} (f : E ⟶ F) : hom K i E →+ hom K i F :=
  ((trueGroups i).map (K ◁ cofRep.map f)).hom

/-- **Linearity of induced maps.** -/
theorem hmap_smul [IsFibrant K] (i : ℤ) {E F : SymmetricSpectrum} (f : E ⟶ F) (a : Coef K) (x : hom K i E) :
    hmapAdd K i f (smul K i a x) = smul K i a (hmapAdd K i f x) := by
  obtain ⟨g, rfl⟩ := cls_surjective K a
  rw [smul_cls, smul_cls]
  change (trueGroups i).map (K ◁ cofRep.map f) ((trueGroups i).map (lmulK K g ▷ cofRep.obj E) x) =
    (trueGroups i).map (lmulK K g ▷ cofRep.obj F) ((trueGroups i).map (K ◁ cofRep.map f) x)
  rw [tg_comp, tg_comp, whisker_exchange]

end StableAdams.AlgebraicPermutativeCategories.CoefProduct.Hom
