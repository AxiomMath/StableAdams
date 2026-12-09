module

public import StableAdams.AlgebraicTopology.Spectra.Sequential.HomotopyCoequalizer.Cylinder.ToCoequalizer
import Mathlib.Algebra.Category.Grp.Biproducts
import StableAdams.AlgebraicTopology.Spectra.Sequential.StableHomotopyGroup.StableWeakEquivalence
import StableAdams.AlgebraicTopology.Spectra.Sequential.MayerVietoris.Gluing
import StableAdams.AlgebraicTopology.Spectra.Sequential.StableHomotopyGroup.Product.Finite
import StableAdams.AlgebraicTopology.Spectra.Sequential.HomotopyCoequalizer.Cylinder.BoundaryInclusion
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Limits HomotopicalAlgebra StableAdams.GammaSpaceHomotopyTheory
open StableAdams.SequentialMappingCone.SequentialCone StableAdams.FreeSequentialSpectra StableAdams.HomotopyCoequalizerCylinder
open WalkingParallelPair WalkingParallelPairHom

set_option backward.isDefEq.respectTransparency false

universe u
noncomputable section
namespace StableAdams.SequentialDerivedCoequalizer

theorem coprod_weak {E F E' F' : Spectrum.{u}} (e : E ⟶ E') (f : F ⟶ F')
    (he : Spectrum.IsStableWeakEquivalence e) (hf : Spectrum.IsStableWeakEquivalence f) :
    Spectrum.IsStableWeakEquivalence (coprod.map e f) := by
  intro n
  let G := Spectrum.stableFunctor n
  have : IsIso (G.map e) := he n
  have : IsIso (G.map f) := hf n
  have h : G.map (coprod.map e f) =
      inv (coprodComparison G E F) ≫ coprod.map (G.map e) (G.map f) ≫
        coprodComparison G E' F' := by
    rw [IsIso.eq_inv_comp]
    exact coprodComparison_natural G e f
  change IsIso (G.map (coprod.map e f))
  rw [h]
  infer_instance

theorem tensor_interval_weak {E F : Spectrum.{u}} (e : E ⟶ F)
    (he : Spectrum.IsStableWeakEquivalence e) :
    Spectrum.IsStableWeakEquivalence (Spectrum.tensorMapLeft e interval) := by
  change RelativeCategoryHammocks.stableWeakEquivalences _
  have hF : RelativeCategoryHammocks.stableWeakEquivalences (intervalProjection F) := projection_weak F
  apply RelativeCategoryHammocks.stableWeakEquivalences.of_postcomp _ _ hF
  rw [projection_naturality]
  exact RelativeCategoryHammocks.stableWeakEquivalences.comp_mem _ _ (projection_weak E) he

theorem cylinderMap_weak {E F E' F' : Spectrum.{u}} {a b : E ⟶ F} {a' b' : E' ⟶ F'}
    (e : E ⟶ E') (f : F ⟶ F')
    (ha : a ≫ f = e ≫ a') (hb : b ≫ f = e ≫ b')
    (he : Spectrum.IsStableWeakEquivalence e) (hf : Spectrum.IsStableWeakEquivalence f) :
    Spectrum.IsStableWeakEquivalence (cylinderMap e f ha hb) := by
  apply StablePushoutMayerVietoris.stableGluing (cylinderIsPushout a b) (cylinderIsPushout a' b')
    (coprod.map e e) (Spectrum.tensorMapLeft e interval) f (cylinderMap e f ha hb)
  · apply coprod.hom_ext
    · simp only [endpoints, coprod.inl_desc_assoc, coprod.inl_map_assoc,
        coprod.inl_desc, Category.assoc]
      exact endpoint_naturality e 0
    · simp only [endpoints, coprod.inr_desc_assoc, coprod.inr_map_assoc,
        coprod.inr_desc, Category.assoc]
      exact endpoint_naturality e 1
  · apply coprod.hom_ext
    · simpa only [coprod.inl_desc_assoc, coprod.inl_map_assoc, coprod.inl_desc, Category.assoc] using ha
    · simpa only [coprod.inr_desc_assoc, coprod.inr_map_assoc, coprod.inr_desc, Category.assoc] using hb
  · exact base_map e f ha hb
  · exact homotopy_map e f ha hb
  · exact coprod_weak e e he he
  · exact tensor_interval_weak e he
  · exact hf

def cylinderFunctor : (WalkingParallelPair ⥤ Spectrum.{u}) ⥤ Spectrum.{u} where
  obj X := parallelCylinder (X.map left) (X.map right)
  map f := cylinderMap (f.app zero) (f.app one) (f.naturality left) (f.naturality right)
  map_id X := by
    apply pushout.hom_ext
    · change base _ _ ≫ cylinderMap _ _ _ _ = base _ _ ≫ 𝟙 _
      rw [base_map, NatTrans.id_app, Category.id_comp, Category.comp_id]
    · change homotopy _ _ ≫ cylinderMap _ _ _ _ = homotopy _ _
      rw [homotopy_map]
      change (Spectrum.tensorLeft interval).map (𝟙 _) ≫ _ = _
      rw [CategoryTheory.Functor.map_id, Category.id_comp]
  map_comp f g := by
    apply pushout.hom_ext
    · change base _ _ ≫ cylinderMap _ _ _ _ = base _ _ ≫ (cylinderMap _ _ _ _ ≫ _)
      simp only [← Category.assoc, base_map, NatTrans.comp_app]
      simp only [Category.assoc, base_map]
    · change homotopy _ _ ≫ cylinderMap _ _ _ _ = homotopy _ _ ≫ (cylinderMap _ _ _ _ ≫ _)
      simp only [← Category.assoc, homotopy_map, NatTrans.comp_app]
      rw [Category.assoc, homotopy_map]
      change (Spectrum.tensorLeft interval).map (_ ≫ _) ≫ _ = _
      rw [CategoryTheory.Functor.map_comp, Category.assoc]
      rfl

theorem cylinderFunctor_weak {X Y : WalkingParallelPair ⥤ Spectrum.{u}} (f : X ⟶ Y)
    (hf : ∀ k, Spectrum.IsStableWeakEquivalence (f.app k)) :
    Spectrum.IsStableWeakEquivalence (cylinderFunctor.map f) :=
  cylinderMap_weak _ _ (f.naturality left) (f.naturality right) (hf zero) (hf one)

end StableAdams.SequentialDerivedCoequalizer
