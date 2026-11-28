module

public import StableAdams.AlgebraicTopology.Spectra.StableHomotopyCategory.SphereFamily.Representability
public import StableAdams.AlgebraicTopology.Spectra.Homology.ExternalProduct.SphereFamily
import Mathlib.CategoryTheory.EffectiveEpi.Comp
import Mathlib.CategoryTheory.ExtremalEpi
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The external product on true stable groups

In `H = SpectralMonoidalHo` with `π_q Y = (trueGroupsLoc q).obj (G Y)`:

* `piH`, `pmap`; `repM_symm_comp` (`repM⁻¹ (f_* x) = repM⁻¹ x ≫ f`);
* **`ext i j k h x y : π_k (X ⊗ Y)`** (`x ∈ π_i X`, `y ∈ π_j Y`, `i + j = k`) through `repM` and `prodh`;
* **`ext_natural`** (for all morphisms of `H` in both variables), **`ext_unit_left`** (the unit
  `1 ∈ π₀ 𝟙`);
* the shift `σ x = ext 1 i (ι) x : π_{i+1} (L ⊗ X)`, **`σ_bijective`**, **`ext_assoc_ι`**.
-/

open CategoryTheory Limits MonoidalCategory MorphismProperty HomotopicalAlgebra

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace StableAdams.AlgebraicPermutativeCategories.CoefProduct.Ho

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymStab StableAdams.ConnectiveComplexKTheory.ModStab StableAdams.MonoidalStableHomotopyCategory

attribute [local instance] StableAdams.ConnectiveComplexKTheory.SymStab.stableModelStructure

/-- True groups of objects of `H`. -/
abbrev piH (q : ℤ) (Y : H) : Type := ((trueGroupsLoc q).obj (G.obj Y) : Type)

/-- True groups of morphisms of `H`. -/
def pmap (q : ℤ) {Y Y' : H} (f : Y ⟶ Y') : piH q Y →+ piH q Y' := ((trueGroupsLoc q).map (G.map f)).hom

theorem pmap_comp (q : ℤ) {Y Y' Y'' : H} (f : Y ⟶ Y') (g : Y' ⟶ Y'') (x : piH q Y) :
    pmap q (f ≫ g) x = pmap q g (pmap q f x) := by
  simp [pmap, Functor.map_comp]

theorem pmap_id (q : ℤ) (Y : H) (x : piH q Y) : pmap q (𝟙 Y) x = x := by
  simp [pmap]

theorem repM_comp' (q : ℤ) {Y Y' : H} (φ : hoD.S q ⟶ Y) (ψ : Y ⟶ Y') :
    repM q Y' (φ ≫ ψ) = pmap q ψ (repM q Y φ) := repM_comp q φ ψ

theorem repM_symm_comp (q : ℤ) {Y Y' : H} (f : Y ⟶ Y') (x : piH q Y) :
    (repM q Y').symm (pmap q f x) = (repM q Y).symm x ≫ f := by
  rw [Equiv.symm_apply_eq, repM_comp, Equiv.apply_symm_apply]
  rfl

/-- **The external product of true groups.** -/
def ext (i j k : ℤ) (h : i + j = k) {X Y : H} (x : piH i X) (y : piH j Y) : piH k (X ⊗ Y) :=
  repM k (X ⊗ Y) (hoD.prodh i j k h ((repM i X).symm x) ((repM j Y).symm y))

/-- **Naturality of the external product.** -/
theorem ext_natural (i j k : ℤ) (h : i + j = k) {X Y X' Y' : H} (f : X ⟶ X') (g : Y ⟶ Y') (x : piH i X)
    (y : piH j Y) : ext i j k h (pmap i f x) (pmap j g y) = pmap k (f ⊗ₘ g) (ext i j k h x y) := by
  unfold ext
  rw [repM_symm_comp, repM_symm_comp, InvData.prodh_natural, repM_comp]
  rfl

/-- The unit class `1 ∈ π₀ 𝟙`. -/
def oneH : piH 0 (𝟙_ H) := repM 0 _ hoD.one

theorem ext_unit_left (j : ℤ) {Y : H} (y : piH j Y) :
    ext 0 j j (by omega) oneH y = pmap j (λ_ Y).inv y := by
  unfold ext oneH
  rw [Equiv.symm_apply_apply, InvData.prodh_unit_left, repM_comp, Equiv.apply_symm_apply]
  rfl

/-- The class `ι ∈ π₁ L`. -/
def ιH : piH 1 hoD.L := repM 1 _ hoD.ι

/-- **The shift** `π_i X → π_{i+1} (L ⊗ X)`. -/
def σ (i : ℤ) {X : H} (x : piH i X) : piH (i + 1) (hoD.L ⊗ X) := ext 1 i (i + 1) (by omega) ιH x

theorem σ_eq (i : ℤ) {X : H} (x : piH i X) :
    σ i x = repM (i + 1) _ ((hoD.θh i (i + 1) rfl).hom ≫ hoD.L ◁ (repM i X).symm x) := by
  unfold σ ext ιH
  rw [Equiv.symm_apply_apply, InvData.prodh_ι]

/-- **The shift is bijective.** -/
theorem σ_bijective (i : ℤ) (X : H) : Function.Bijective (σ i (X := X)) := by
  have e : σ i (X := X) = (repM (i + 1) _) ∘ (fun φ => (hoD.θh i (i + 1) rfl).hom ≫ φ) ∘
      (fun ψ => hoD.L ◁ ψ) ∘ (repM i X).symm := by
    funext x; exact σ_eq i x
  rw [e]
  refine (repM _ _).bijective.comp (Function.Bijective.comp ?_ (Function.Bijective.comp ?_ (repM i X).symm.bijective))
  · exact ⟨fun a b hab => (cancel_epi _).1 hab, fun c => ⟨(hoD.θh i (i + 1) rfl).inv ≫ c, by simp⟩⟩
  · exact (hoD.ff.map_bijective (X := hoD.S i) (Y := X))

/-- **Associativity with the shift class.** -/
theorem ext_assoc_ι (i j : ℤ) {X Y : H} (x : piH i X) (y : piH j Y) :
    pmap (i + j + 1) (α_ hoD.L X Y).inv (ext 1 (i + j) (i + j + 1) (by omega) ιH (ext i j (i + j) rfl x y)) =
      ext (i + 1) j (i + j + 1) (by omega) (σ i x) y := by
  unfold σ ext ιH
  simp only [Equiv.symm_apply_apply]
  rw [← repM_comp', InvData.prodh_assoc_ι]

end StableAdams.AlgebraicPermutativeCategories.CoefProduct.Ho
