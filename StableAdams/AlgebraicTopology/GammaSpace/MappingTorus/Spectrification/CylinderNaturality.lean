module

public import StableAdams.AlgebraicTopology.GammaSpace.MappingTorus.Spectrification.InvariantExtension
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Naturality of the bound Segal cylinder comparison

Forward maps of strict parallel pairs preserve the actual base and full interval
cocones. Spectrification identifies the resulting Γ pushout map with the retained
spectral cylinder map, without choosing an inverse of either base map.
-/

open CategoryTheory Limits Opposite Simplicial StableAdams.GammaSpaceHomotopyTheory StableAdams.SectionedFibrationClassification.BFGamma
open StableAdams.SequentialMappingCone.SequentialCone StableAdams.FreeSequentialSpectra StableAdams.HomotopyCoequalizerCylinder
noncomputable section
universe u
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace StableAdams.ArithmeticFractureSquare.ClassicalAdams.SegalInterval

/-- Inverse Segal tensor comparison is natural in the Γ diagram as well as its parameter. -/
theorem nablaTensInv_natural_left {B B' : GammaSpace.{u}} (i : B ⟶ B') (K : SSet.{u}) :
    Spectrum.tensorMapLeft (GammaSpace.nablaMap i) K ≫ nablaTensInv B' K =
      nablaTensInv B K ≫ GammaSpace.nablaMap (tensMapL i K) :=
  Spectrum.hom_ext fun _ => NatTrans.ext <| funext fun _ =>
    PointedSmash.hom_ext fun _ _ => rfl

variable {B C B' C' : GammaSpace.{u}} {a b : B ⟶ C} {a' b' : B' ⟶ C'}
  (i : B ⟶ B') (j : C ⟶ C') (ha : a ≫ j = i ≫ a') (hb : b ≫ j = i ≫ b')

include ha hb in
/-- The ordered Γ two-point map commutes with a supplied map of parallel pairs. -/
theorem endptGamma_natural :
    endptGamma a b ≫ j = tensMapL i twoPoints ≫ endptGamma a' b' := by
  apply gamma_hom_ext
  intro S
  apply NatTrans.ext
  funext k
  apply PointedSmash.hom_ext
  intro x y
  rcases y with _ | ⟨_ | _⟩
  · exact ((j.hom.app S |>.app k).map_point)
  · exact congrFun (congrArg Pointed.Hom.toFun
      (congrArg (fun m : B ⟶ C' => (m.hom.app S).app k) ha)) x
  · exact congrFun (congrArg Pointed.Hom.toFun
      (congrArg (fun m : B ⟶ C' => (m.hom.app S).app k) hb)) x

/-- The forward map of actual Γ interval pushouts. -/
def gammaCylinderMap : gammaCylinder a b ⟶ gammaCylinder a' b' :=
  pushout.desc (tensMapL i interval ≫ gammaHomotopy a' b') (j ≫ gammaBase a' b') (by
    rw [← Category.assoc, tensMap_exchange, Category.assoc,
      show tensMapR B' ends ≫ gammaHomotopy a' b' =
        endptGamma a' b' ≫ gammaBase a' b' from pushout.condition,
      ← Category.assoc, ← endptGamma_natural i j ha hb, Category.assoc])

@[simp] theorem gammaCylinderMap_base :
    gammaBase a b ≫ gammaCylinderMap i j ha hb = j ≫ gammaBase a' b' :=
  pushout.inr_desc _ _ _

/-- Naturality uses the entire actual Γ interval, not merely its endpoints. -/
theorem gammaCylinderMap_interval :
    gammaHomotopy a b ≫ gammaCylinderMap i j ha hb = tensMapL i interval ≫ gammaHomotopy a' b' :=
  pushout.inl_desc _ _ _

/-- The spectrified maps commute with both actual spectral parallel-pair arrows. -/
theorem nabla_parallelMap (h : a ≫ j = i ≫ a') :
    GammaSpace.nablaMap a ≫ GammaSpace.nablaMap j =
      GammaSpace.nablaMap i ≫ GammaSpace.nablaMap a' := by
  change nablaFunctor.map a ≫ nablaFunctor.map j = nablaFunctor.map i ≫ nablaFunctor.map a'
  rw [← Functor.map_comp, ← Functor.map_comp, h]

/-- The Segal comparison is a natural transformation on the literal pushout cocones. -/
theorem comparison_natural :
    cylinderMap (GammaSpace.nablaMap i) (GammaSpace.nablaMap j)
        (nabla_parallelMap i j ha) (nabla_parallelMap i j hb) ≫ comparison a' b' =
      comparison a b ≫ GammaSpace.nablaMap (gammaCylinderMap i j ha hb) := by
  apply pushout.hom_ext
  · change base (GammaSpace.nablaMap a) (GammaSpace.nablaMap b) ≫ _ =
      base (GammaSpace.nablaMap a) (GammaSpace.nablaMap b) ≫ _
    rw [← Category.assoc, base_map, Category.assoc, comparison_base,
      ← Category.assoc, comparison_base]
    change nablaFunctor.map j ≫ nablaFunctor.map (gammaBase a' b') =
      nablaFunctor.map (gammaBase a b) ≫ nablaFunctor.map (gammaCylinderMap i j ha hb)
    rw [← Functor.map_comp, ← Functor.map_comp, gammaCylinderMap_base]
  · change homotopy (GammaSpace.nablaMap a) (GammaSpace.nablaMap b) ≫ _ =
      homotopy (GammaSpace.nablaMap a) (GammaSpace.nablaMap b) ≫ _
    simp only [← Category.assoc, homotopy_map]
    rw [Category.assoc (Spectrum.tensorMapLeft (GammaSpace.nablaMap i) interval),
      comparison_interval, comparison_interval, ← Category.assoc,
      nablaTensInv_natural_left]
    simp only [Category.assoc]
    change nablaTensInv B interval ≫
        (nablaFunctor.map (tensMapL i interval) ≫ nablaFunctor.map (gammaHomotopy a' b')) =
      nablaTensInv B interval ≫
        (nablaFunctor.map (gammaHomotopy a b) ≫ nablaFunctor.map (gammaCylinderMap i j ha hb))
    rw [← Functor.map_comp, ← Functor.map_comp, gammaCylinderMap_interval]

/-- Identity-endpoint comparison is natural for actual forward equivariant Γ maps. -/
theorem endomorphismComparison_natural {B B' : GammaSpace.{u}}
    (f : B ⟶ B) (f' : B' ⟶ B') (i : B ⟶ B') (hi : f ≫ i = i ≫ f') :
    cylinderMap (GammaSpace.nablaMap i) (GammaSpace.nablaMap i) (by simp)
        (nabla_parallelMap i i hi) ≫ endomorphismComparison f' =
      endomorphismComparison f ≫
        GammaSpace.nablaMap (gammaCylinderMap i i (by simp) hi) := by
  apply pushout.hom_ext
  · change base (𝟙 B.nabla) (GammaSpace.nablaMap f) ≫ _ =
      base (𝟙 B.nabla) (GammaSpace.nablaMap f) ≫ _
    simp only [← Category.assoc, base_map]
    rw [Category.assoc, endomorphismComparison_base, endomorphismComparison_base]
    change nablaFunctor.map i ≫ nablaFunctor.map (gammaBase (𝟙 B') f') =
      nablaFunctor.map (gammaBase (𝟙 B) f) ≫
        nablaFunctor.map (gammaCylinderMap i i (by simp) hi)
    rw [← Functor.map_comp, ← Functor.map_comp, gammaCylinderMap_base]
  · change homotopy (𝟙 B.nabla) (GammaSpace.nablaMap f) ≫ _ =
      homotopy (𝟙 B.nabla) (GammaSpace.nablaMap f) ≫ _
    simp only [← Category.assoc, homotopy_map]
    rw [Category.assoc (Spectrum.tensorMapLeft (GammaSpace.nablaMap i) interval),
      endomorphismComparison_interval, endomorphismComparison_interval,
      ← Category.assoc, nablaTensInv_natural_left]
    simp only [Category.assoc]
    change nablaTensInv B interval ≫
        (nablaFunctor.map (tensMapL i interval) ≫ nablaFunctor.map (gammaHomotopy (𝟙 B') f')) =
      nablaTensInv B interval ≫
        (nablaFunctor.map (gammaHomotopy (𝟙 B) f) ≫
          nablaFunctor.map (gammaCylinderMap i i (by simp) hi))
    rw [← Functor.map_comp, ← Functor.map_comp, gammaCylinderMap_interval]

end StableAdams.ArithmeticFractureSquare.ClassicalAdams.SegalInterval
