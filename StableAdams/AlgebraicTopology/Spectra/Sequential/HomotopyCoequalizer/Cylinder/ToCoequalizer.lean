module

public import StableAdams.AlgebraicTopology.Spectra.Sequential.HomotopyCoequalizer.Cylinder.Basic
public import StableAdams.AlgebraicTopology.ModelCategory.BousfieldFriedlander.Strict.SimplicialEnrichment
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Equalizer
import StableAdams.AlgebraicTopology.Spectra.Sequential.StableHomotopyGroup.StableWeakEquivalence
import StableAdams.AlgebraicTopology.Spectra.Sequential.MayerVietoris.Gluing
import StableAdams.AlgebraicTopology.ModelCategory.BousfieldFriedlander.Stable.TensorInvariance
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Limits Opposite Simplicial HomotopicalAlgebra StableAdams.GammaSpaceHomotopyTheory
open StableAdams.SequentialMappingCone.SequentialCone StableAdams.FreeSequentialSpectra
open WalkingParallelPair WalkingParallelPairHom

universe u
noncomputable section

namespace StableAdams.HomotopyCoequalizerCylinder

def intervalProjection (E : Spectrum.{u}) : Spectrum.tensor E interval ⟶ E :=
  Spectrum.tensorMapRight E (CartesianMonoidalCategory.toUnit interval) ≫
    (SignedWordHammockDiagram.StrictSimplicial.tensorUnitIso E).hom

@[simp] theorem endpoint_projection (E : Spectrum.{u}) (i : Fin 2) :
    tensorEndpoint E i ≫ intervalProjection E = 𝟙 E := by
  apply Spectrum.hom_ext
  intro n
  apply NatTrans.ext
  funext k
  apply Pointed.Hom.ext
  funext x
  rfl

theorem projection_naturality {E F : Spectrum.{u}} (f : E ⟶ F) :
    Spectrum.tensorMapLeft f interval ≫ intervalProjection F =
      intervalProjection E ≫ f := by
  unfold intervalProjection
  rw [← Category.assoc, StablePushoutMayerVietoris.tensor_bifunctor, Category.assoc,
    SignedWordHammockDiagram.StrictSimplicial.tensorUnitIso_naturality, Category.assoc]

theorem endpoint_naturality {E F : Spectrum.{u}} (f : E ⟶ F) (i : Fin 2) :
    tensorEndpoint E i ≫ Spectrum.tensorMapLeft f interval = f ≫ tensorEndpoint F i := by
  apply Spectrum.hom_ext
  intro n
  apply NatTrans.ext
  funext k
  apply Pointed.Hom.ext
  funext x
  rfl

theorem projection_weak (E : Spectrum.{u}) :
    Spectrum.IsStableWeakEquivalence (intervalProjection E) := by
  have hv : Spectrum.IsStableWeakEquivalence
      (Spectrum.tensorMapRight E (StablePushoutMayerVietoris.vtx 1)) :=
    RelativeCategoryHammocks.levelWeak_le_stableWeak fun n ↦
      StablePushoutMayerVietoris.smash_plus_weak (E.E n) (StablePushoutMayerVietoris.vtx 1) (StablePushoutMayerVietoris.vtx_weak 1)
  change RelativeCategoryHammocks.stableWeakEquivalences (intervalProjection E)
  change RelativeCategoryHammocks.stableWeakEquivalences (Spectrum.tensorMapRight E (StablePushoutMayerVietoris.vtx 1)) at hv
  apply RelativeCategoryHammocks.stableWeakEquivalences.of_precomp _ _ hv
  have h : Spectrum.tensorMapRight E (StablePushoutMayerVietoris.vtx 1) ≫ intervalProjection E =
      (SignedWordHammockDiagram.StrictSimplicial.tensorUnitIso E).hom := by
    unfold intervalProjection
    rw [← Category.assoc]
    change ((Spectrum.tensorRight E).map (StablePushoutMayerVietoris.vtx 1) ≫
      (Spectrum.tensorRight E).map (CartesianMonoidalCategory.toUnit interval)) ≫ _ = _
    rw [← (Spectrum.tensorRight E).map_comp]
    have he : StablePushoutMayerVietoris.vtx 1 ≫ CartesianMonoidalCategory.toUnit interval = 𝟙 _ :=
      CartesianMonoidalCategory.toUnit_unique _ _
    rw [he]
    erw [(Spectrum.tensorRight E).map_id]
    exact Category.id_comp _
  rw [h]
  exact StablePushoutMayerVietoris.isStableWeak_of_isIso _

variable {E F : Spectrum.{u}} (a b : E ⟶ F)

def coequalizerInterval : Spectrum.tensor E interval ⟶ coequalizer a b :=
  intervalProjection E ≫ a ≫ coequalizer.π a b

@[simp] theorem coequalizerInterval_zero :
    tensorEndpoint E 0 ≫ coequalizerInterval a b = a ≫ coequalizer.π a b := by
  rw [coequalizerInterval, ← Category.assoc, endpoint_projection, Category.id_comp]

@[simp] theorem coequalizerInterval_one :
    tensorEndpoint E 1 ≫ coequalizerInterval a b = b ≫ coequalizer.π a b := by
  rw [coequalizerInterval, ← Category.assoc, endpoint_projection, Category.id_comp,
    coequalizer.condition]

def cylinderToCoequalizer : parallelCylinder a b ⟶ coequalizer a b :=
  pushout.desc (coequalizer.π a b) (coequalizerInterval a b) (by
    apply coprod.hom_ext
    · simp only [coprod.inl_desc_assoc, endpoints, coequalizerInterval_zero]
    · simp only [coprod.inr_desc_assoc, endpoints, coequalizerInterval_one])

@[simp] theorem base_toCoequalizer :
    base a b ≫ cylinderToCoequalizer a b = coequalizer.π a b :=
  pushout.inl_desc _ _ _

@[simp] theorem homotopy_toCoequalizer :
    homotopy a b ≫ cylinderToCoequalizer a b = coequalizerInterval a b :=
  pushout.inr_desc _ _ _

theorem cylinderToCoequalizer_weak
    [∀ n, Mono (PtSSet.toSSet.map ((coprod.desc a b).f n))] :
    Spectrum.IsStableWeakEquivalence (cylinderToCoequalizer a b) := by
  apply StablePushoutMayerVietoris.stableGluing (cylinderIsPushout a b).flip
    (isPushout_coequalizer_coprod a b).flip (𝟙 _) (𝟙 _)
    (intervalProjection E) (cylinderToCoequalizer a b)
  · simp
  · apply coprod.hom_ext
    · simp only [endpoints, coprod.inl_desc_assoc, endpoint_projection, Category.id_comp,
        coprod.inl_desc]
    · simp only [endpoints, coprod.inr_desc_assoc, endpoint_projection, Category.id_comp,
        coprod.inr_desc]
  · exact homotopy_toCoequalizer a b
  · simpa using base_toCoequalizer a b
  · exact StablePushoutMayerVietoris.isStableWeak_of_isIso _
  · exact StablePushoutMayerVietoris.isStableWeak_of_isIso _
  · exact projection_weak E

variable {E' F' : Spectrum.{u}} {a b}
  {a' b' : E' ⟶ F'} (e : E ⟶ E') (f : F ⟶ F')
  (ha : a ≫ f = e ≫ a') (hb : b ≫ f = e ≫ b')

def cylinderMap : parallelCylinder a b ⟶ parallelCylinder a' b' :=
  pushout.desc (f ≫ base a' b')
    (Spectrum.tensorMapLeft e interval ≫ homotopy a' b') (by
      apply coprod.hom_ext
      · simp only [Category.assoc, coprod.inl_desc_assoc, endpoints]
        rw [← Category.assoc (tensorEndpoint E 0), endpoint_naturality]
        rw [Category.assoc, endpoint_zero, ← Category.assoc, ha, Category.assoc]
      · simp only [Category.assoc, coprod.inr_desc_assoc, endpoints]
        rw [← Category.assoc (tensorEndpoint E 1), endpoint_naturality]
        rw [Category.assoc, endpoint_one, ← Category.assoc, hb, Category.assoc])

@[simp] theorem base_map :
    base a b ≫ cylinderMap e f ha hb = f ≫ base a' b' :=
  pushout.inl_desc _ _ _

@[simp] theorem homotopy_map :
    homotopy a b ≫ cylinderMap e f ha hb =
      Spectrum.tensorMapLeft e interval ≫ homotopy a' b' :=
  pushout.inr_desc _ _ _

def coequalizerComparison : coequalizer a b ⟶ coequalizer a' b' :=
  coequalizer.desc (f ≫ coequalizer.π a' b') (by
    rw [← Category.assoc, ha, Category.assoc, coequalizer.condition,
      ← Category.assoc, ← hb, Category.assoc])

@[simp] theorem coequalizerComparison_π :
    coequalizer.π a b ≫ coequalizerComparison e f ha hb =
      f ≫ coequalizer.π a' b' :=
  coequalizer.π_desc _ _

theorem coequalizerInterval_naturality :
    coequalizerInterval a b ≫ coequalizerComparison e f ha hb =
      Spectrum.tensorMapLeft e interval ≫ coequalizerInterval a' b' := by
  simp only [coequalizerInterval, Category.assoc, coequalizerComparison_π]
  rw [← Category.assoc a, ha, Category.assoc,
    ← Category.assoc (Spectrum.tensorMapLeft e interval), projection_naturality,
    Category.assoc]

theorem cylinderToCoequalizer_naturality :
    cylinderToCoequalizer a b ≫ coequalizerComparison e f ha hb =
      cylinderMap e f ha hb ≫ cylinderToCoequalizer a' b' := by
  apply pushout.hom_ext
  · change base a b ≫ (cylinderToCoequalizer a b ≫ coequalizerComparison e f ha hb) =
      base a b ≫ (cylinderMap e f ha hb ≫ cylinderToCoequalizer a' b')
    rw [← Category.assoc, base_toCoequalizer, coequalizerComparison_π,
      ← Category.assoc, base_map, Category.assoc, base_toCoequalizer]
  · change homotopy a b ≫ (cylinderToCoequalizer a b ≫ coequalizerComparison e f ha hb) =
      homotopy a b ≫ (cylinderMap e f ha hb ≫ cylinderToCoequalizer a' b')
    rw [← Category.assoc, homotopy_toCoequalizer, coequalizerInterval_naturality,
      ← Category.assoc, homotopy_map, Category.assoc, homotopy_toCoequalizer]

end StableAdams.HomotopyCoequalizerCylinder
