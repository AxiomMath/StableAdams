module

public import StableAdams.AlgebraicTopology.Spectra.Homology.Basic
import StableAdams.Tactic.Extensions

@[expose] public section

attribute [local irreducible] StableAdams.SectionedFibrationClassification.SymSp.RelSmash.relMonoidal

/-!
# The external product on true groups of arbitrary spectra

For symmetric spectra `M`, `N` (not necessarily cofibrant), through the cofibrant replacement `q : QM ⟶ M`:

* `cq`, `toHq`: `π_i M ≃+ π_i (QM)` and its class in `H = SpectralMonoidalHo`;
* **`extS i j k h x y = π_k(q ⊗ q) (ext x y) : π_k (M ⊗ N)`**, the external product of the `ext`;
* **`extS_add_left`**, **`extS_add_right`** (biadditivity);
* **`toHq_natural`**, **`extS_natural`**: natural for every pair of point-set maps `f : M ⟶ M'`, `g : N ⟶ N'`.
-/

open CategoryTheory Limits MonoidalCategory MorphismProperty HomotopicalAlgebra MonObj

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace StableAdams.AlgebraicPermutativeCategories.CoefProduct.Hom

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymStab StableAdams.ConnectiveComplexKTheory.SymStab StableAdams.ConnectiveComplexKTheory.ModStab
open StableAdams.MonoidalStableHomotopyCategory StableAdams.SectionedFibrationClassification.CWedge StableAdams.SymmetricMonoidalLocalization.CentralMonoidal
open StableAdams.SymmetricMonoidalLocalization.DerivedSymmetric StableAdams.AlgebraicPermutativeCategories.CoefProduct.Ho StableAdams.SectionedFibrationClassification.SymSp StableAdams.SectionedFibrationClassification.SymSp.ProjLevel

attribute [local instance] stableModelStructure

/-- `π_i (QM) ≃+ π_i M`. -/
def cq (i : ℤ) (M : SymmetricSpectrum) : ((trueGroups i).obj (Kq M).obj : Type) ≃+ ((trueGroups i).obj M : Type) :=
  AddEquiv.ofBijective ((trueGroups i).map (cofRepπ.app M)).hom (trueGroups_bij _ (q_WOmega M) i)

/-- The class in `H` of an element of `π_i M`. -/
def toHq (i : ℤ) {M : SymmetricSpectrum} (x : ((trueGroups i).obj M : Type)) : piH i (ob (Kq M)) :=
  (Φ0 i _).symm ((cq i M).symm x)

/-- **The external product of true groups of arbitrary spectra.** -/
def extS (i j k : ℤ) (h : i + j = k) {M N : SymmetricSpectrum} (x : ((trueGroups i).obj M : Type))
    (y : ((trueGroups j).obj N : Type)) : ((trueGroups k).obj (M ⊗ N) : Type) :=
  (trueGroups k).map (cofRepπ.app M ⊗ₘ cofRepπ.app N)
    (Φ0 k (Kq M ⊗ Kq N) (pmap k (μI _ _).hom (ext i j k h (toHq i x) (toHq j y))))

theorem toHq_add (i : ℤ) {M : SymmetricSpectrum} (x x' : ((trueGroups i).obj M : Type)) :
    toHq i (x + x') = toHq i x + toHq i x' := by
  simp [toHq, map_add]

theorem extS_add_left (i j k : ℤ) (h : i + j = k) {M N : SymmetricSpectrum} (x x' : ((trueGroups i).obj M : Type))
    (y : ((trueGroups j).obj N : Type)) : extS i j k h (x + x') y = extS i j k h x y + extS i j k h x' y := by
  have e := ext_add_left i j k h (Kq M) (Kq N) (toHq i x) (toHq i x') (toHq j y)
  unfold extS
  rw [toHq_add, e, map_add, map_add, map_add]

theorem extS_add_right (i j k : ℤ) (h : i + j = k) {M N : SymmetricSpectrum} (x : ((trueGroups i).obj M : Type))
    (y y' : ((trueGroups j).obj N : Type)) : extS i j k h x (y + y') = extS i j k h x y + extS i j k h x y' := by
  have e := ext_add_right i j k h (Kq M) (Kq N) (toHq i x) (toHq j y) (toHq j y')
  unfold extS
  rw [toHq_add, e, map_add, map_add, map_add]

/-- The cofibrant replacement of a point-set map, in `CofSp`. -/
abbrev qmap {M M' : SymmetricSpectrum} (f : M ⟶ M') : Kq M ⟶ Kq M' := cofHom (X := Kq M) (Y := Kq M') (cofRep.map f)

theorem cq_natural (i : ℤ) {M M' : SymmetricSpectrum} (f : M ⟶ M') (z : ((trueGroups i).obj (Kq M).obj : Type)) :
    cq i M' ((trueGroups i).map (cofRep.map f) z) = (trueGroups i).map f (cq i M z) := by
  change (trueGroups i).map (cofRepπ.app M') ((trueGroups i).map (cofRep.map f) z) =
    (trueGroups i).map f ((trueGroups i).map (cofRepπ.app M) z)
  have e := congrArg (fun φ => (trueGroups i).map φ z) (cofRepπ.naturality f)
  simp only [Functor.map_comp, ConcreteCategory.comp_apply] at e
  exact e

/-- **`toHq` is natural for every point-set map.** -/
theorem toHq_natural (i : ℤ) {M M' : SymmetricSpectrum} (f : M ⟶ M') (x : ((trueGroups i).obj M : Type)) :
    toHq i ((trueGroups i).map f x) = pmap i (cofibrantToMonoidalHo.map (qmap f)) (toHq i x) := by
  unfold toHq
  rw [AddEquiv.symm_apply_eq, AddEquiv.symm_apply_eq, Φ0_natural, AddEquiv.apply_symm_apply]
  change _ = cq i M' ((trueGroups i).map (cofRep.map f) _)
  rw [cq_natural, AddEquiv.apply_symm_apply]

theorem μI_natural {X Y X' Y' : CofSp} (a : X ⟶ X') (b : Y ⟶ Y') :
    (cofibrantToMonoidalHo.map a ⊗ₘ cofibrantToMonoidalHo.map b) ≫ (μI X' Y').hom =
      (μI X Y).hom ≫ cofibrantToMonoidalHo.map (a ⊗ₘ b) := by
  rw [Functor.Monoidal.μIso_hom, Functor.Monoidal.μIso_hom, Functor.LaxMonoidal.μ_natural]

/-- **The external product is natural for every pair of point-set maps.** -/
theorem extS_natural (i j k : ℤ) (h : i + j = k) {M N M' N' : SymmetricSpectrum} (f : M ⟶ M') (g : N ⟶ N')
    (x : ((trueGroups i).obj M : Type)) (y : ((trueGroups j).obj N : Type)) :
    extS i j k h ((trueGroups i).map f x) ((trueGroups j).map g y) = (trueGroups k).map (f ⊗ₘ g) (extS i j k h x y) := by
  unfold extS
  rw [toHq_natural, toHq_natural, ext_natural, ← pmap_comp, μI_natural, pmap_comp,
    Φ0_natural]
  generalize Φ0 k (Kq M ⊗ Kq N) _ = w
  have e : (qmap f ⊗ₘ qmap g).hom ≫ (cofRepπ.app M' ⊗ₘ cofRepπ.app N') =
      (cofRepπ.app M ⊗ₘ cofRepπ.app N) ≫ (f ⊗ₘ g) := by
    change (cofRep.map f ⊗ₘ cofRep.map g) ≫ (cofRepπ.app M' ⊗ₘ cofRepπ.app N') = _
    rw [MonoidalCategory.tensorHom_comp_tensorHom, MonoidalCategory.tensorHom_comp_tensorHom, cofRepπ.naturality, cofRepπ.naturality]
    rfl
  have e2 := congrArg (fun φ => (trueGroups k).map φ w) e
  simp only [Functor.map_comp, ConcreteCategory.comp_apply] at e2
  exact e2

end StableAdams.AlgebraicPermutativeCategories.CoefProduct.Hom
