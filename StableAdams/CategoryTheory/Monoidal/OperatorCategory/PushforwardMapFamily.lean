module

public import StableAdams.AlgebraicTopology.Quasicategory.SymmetricMonoidal.Localization.CofibrantSymmetricSpectra
import Mathlib.Tactic.TypeStar
import StableAdams.CategoryTheory.Monoidal.OrderedTensor.BlockAssociativity
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory MonoidalCategory
open StableAdams.SectionedFibrationClassification.Shuffle
open StableAdams.SymmetricMonoidalLocalization.CentralMonoidal
open StableAdams.SymmetricMonoidalLocalization.DerivedSymmetric

noncomputable section

namespace StableAdams.EvenPicardSpectrum.MayRectification

variable {C : Type*} [Category C] [MonoidalCategory C] [SymmetricCategory C]

omit [SymmetricCategory C] in
theorem blockMap_of_mapFam {ι κ : Type*} (X Y : ι → C) (φ : ∀ i, X i ⟶ Y i)
    (B : κ → List ι) (l : List κ) :
    blockMap X B B (fun j ↦ mapFam φ (B j)) l = mapFam φ (l.flatMap B) := by
  rw [blockMap, ← Category.assoc, ← flatIso_natural X B φ l,
    Category.assoc, Iso.hom_inv_id, Category.comp_id]

theorem push_common_slotMap {k n m : ℕ} (σ : Fin k → Fin (n + 1)) (X Y : Fin k → C)
    (φ : ∀ i, X i ⟶ Y i) (d : Fin (n + 1) → Fin (m + 1)) (h : d 0 = 0) (i : Fin m) :
    (push d h).map (show (⟨k, σ, X⟩ : SObj C n) ⟶ (⟨k, σ, Y⟩ : SObj C n) from
        fun j ↦ mapFam φ (fibL σ j.succ)) i =
      mapFam φ (fibL (fun j ↦ d (σ j)) i.succ) := by
  let P := perm_blk σ d h i
  change permMap X P.symm ≫ blockMap X _ _ (fun j ↦ mapFam φ (fibL σ j.succ)) (blkL d i) ≫
    permMap Y P = _
  rw [blockMap_of_mapFam, permMap_natural (X := X) φ P, ← Category.assoc (permMap X P.symm),
    permMap_comp_symm X (nodup_fibL _ _) P.symm, Category.id_comp]

theorem sgl_mapFam_natural {n : ℕ} (X Y : Fin n → CofSp) (φ : ∀ i, X i ⟶ Y i) (j : Fin n) :
    mapFam φ (fibL Fin.succ j.succ) ≫ (sgl Y j).hom = (sgl X j).hom ≫ φ j := by
  change mapFam φ (fibL Fin.succ j.succ) ≫
      eqToHom (congrArg (tensorFam Y) (fib_succ j)) ≫ (ρ_ (Y j)).hom =
    (eqToHom (congrArg (tensorFam X) (fib_succ j)) ≫ (ρ_ (X j)).hom) ≫ φ j
  rw [reassoc_of% (mapFam_eqToHom φ (fib_succ j)), Category.assoc]
  change _ ≫ (φ j ⊗ₘ 𝟙 (𝟙_ CofSp)) ≫ (ρ_ (Y j)).hom =
    _ ≫ (ρ_ (X j)).hom ≫ φ j
  rw [tensorHom_id, rightUnitor_naturality]

theorem sgl_inv_mapFam_natural {n : ℕ} (X Y : Fin n → CofSp) (φ : ∀ i, X i ⟶ Y i) (j : Fin n) :
    (sgl X j).inv ≫ mapFam φ (fibL Fin.succ j.succ) =
      φ j ≫ (sgl Y j).inv := by
  have h := congrArg (fun f ↦ (sgl X j).inv ≫ f ≫ (sgl Y j).inv) (sgl_mapFam_natural X Y φ j)
  simpa only [Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id, Category.comp_id] using h

end StableAdams.EvenPicardSpectrum.MayRectification
