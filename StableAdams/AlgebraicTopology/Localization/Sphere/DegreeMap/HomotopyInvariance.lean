module

public import StableAdams.AlgebraicTopology.Localization.SuspensionSpectrum.HomotopyInvarianceSimplicial
public import StableAdams.AlgebraicTopology.Localization.Spectra.SuspensionSpectrum
public import StableAdams.AlgebraicTopology.Completion.ModP.EilenbergMacLane.Torsion
public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.SingularSet.PointedCofiber
import StableAdams.AlgebraicTopology.Spectra.Symmetric.Free.LevelEquivalence
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.SingularSet.Cylinder
import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.Basic
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Limits MonoidalCategory Simplicial Topology
open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.AlgebraicPermutativeCategories.KuSpectrumComparison
open StableAdams.SymmetricMonoidalLocalization.DerivedSymmetric StableAdams.AlgebraicPermutativeCategories.CoefProduct.Ho
open StableAdams.SymmetricMonoidalLocalization.CentralMonoidal StableAdams.IntervalObjectMappingCone StableAdams.MonoidalStableHomotopyCategory
open StableAdams.SectionedFibrationClassification.SymSp StableAdams.SectionedFibrationClassification.SymStab StableAdams.ConnectiveComplexKTheory.SymStab
open StableAdams.PLocalPicardGroup.SuspHomology
open StableAdams.RetractiveCofiber.OrdinarySpanFibre StableAdams.ConnectiveComplexKTheory.CWTransport
open StableAdams.ArithmeticFractureSquare.CompactTest

noncomputable section

namespace StableAdams.LocalizedTwoSphere.LocalizationDegree

abbrev freeH := fzC ⋙ cofibrantToMonoidalHo

theorem freeH_isIso {K L : PointedSSet.{0}} (f : K ⟶ L)
    (hf : StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence f.right) : IsIso (freeH.map f) :=
  isIso_of_hom (fzC.map f) (levelW_le_WOmega _ (freeMap_levelW_of_weak 0 f hf))

theorem freeH_eq_of_htpy {K L : PointedSSet.{0}} (G : K ⊗ Iplus ⟶ L) :
    freeH.map (endIncl K 0 ≫ G) = freeH.map (endIncl K 1 ≫ G) := by
  have hc : ∀ i, freeH.map (endIncl K i) ≫ freeH.map (cylProjP K) = 𝟙 _ := fun i => by
    rw [← freeH.map_comp, endIncl_cylProjP, CategoryTheory.Functor.map_id]
  have : IsIso (freeH.map (endIncl K 0)) := freeH_isIso _ (endIncl_weak K 0)
  have : IsIso (freeH.map (endIncl K 0) ≫ freeH.map (cylProjP K)) := by
    rw [hc 0]; infer_instance
  have : IsIso (freeH.map (cylProjP K)) := IsIso.of_isIso_comp_left (freeH.map (endIncl K 0)) _
  have he : freeH.map (endIncl K 0) = freeH.map (endIncl K 1) :=
    (cancel_mono (freeH.map (cylProjP K))).1 ((hc 0).trans (hc 1).symm)
  rw [freeH.map_comp (endIncl K 0) G, freeH.map_comp (endIncl K 1) G, he]

open CartesianMonoidalCategory in
theorem freeH_eq_of_cartHtpy {K L : PointedSSet.{0}} (G : K.right ⊗ Δ[1] ⟶ L.right)
    (hb : K.hom ▷ Δ[1] ≫ G = toPt _ ≫ L.hom) (f₀ f₁ : K ⟶ L)
    (h₀ : SSet.ι₀ ≫ G = f₀.right) (h₁ : SSet.ι₁ ≫ G = f₁.right) :
    freeH.map f₀ = freeH.map f₁ := by
  rw [← endIncl_htpyG G hb 0 f₀ h₀, ← endIncl_htpyG G hb 1 f₁ h₁]
  exact freeH_eq_of_htpy (htpyG G hb)

theorem freeH_eq_of_topHtpy {Y Z : TopCat.{0}} {y₀ : Y} {z₀ : Z}
    (f₀ f₁ : Y ⟶ Z) (hf₀ : f₀ y₀ = z₀) (hf₁ : f₁ y₀ = z₀)
    (h : C(unitInterval × Y, Z)) (h0 : ∀ y, h (0, y) = f₀ y)
    (h1 : ∀ y, h (1, y) = f₁ y) (hb : ∀ t, h (t, y₀) = z₀) :
    freeH.map (ptMap (pointSingMap f₀ hf₀)) =
      freeH.map (ptMap (pointSingMap f₁ hf₁)) := by
  obtain ⟨G, -, hG⟩ := StableAdams.SectionedFibrationClassification.continuous_homotopy_singular_cylinder f₀ f₁ h h0 h1
  refine freeH_eq_of_cartHtpy (K := ptOf (pointSing Y y₀))
    (L := ptOf (pointSing Z z₀)) G.h ?_ _ _ G.h₀ G.h₁
  ext n ⟨c, a⟩
  apply (TopCat.toSSetObjEquivSet Z n).injective
  refine ContinuousMap.ext fun s => ?_
  exact hG y₀ z₀ hb n _ (fun _ => rfl) a s

def singMap {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {x : X} {y : Y} (f : PtMapSet x y) : sT (TopCat.of X) x ⟶ sT (TopCat.of Y) y :=
  ptMap (pointSingMap (TopCat.ofHom f.1) f.2)

theorem singMap_id {X : Type} [TopologicalSpace X] (x : X) :
    singMap (⟨ContinuousMap.id X, rfl⟩ : PtMapSet x x) = 𝟙 _ := by
  apply Under.UnderMorphism.ext
  exact TopCat.toSSet.map_id _

theorem singMap_comp {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] {x : X} {y : Y} {z : Z} (f : PtMapSet x y) (g : PtMapSet y z) :
    singMap ⟨g.1.comp f.1, (congrArg g.1 f.2).trans g.2⟩ = singMap f ≫ singMap g := by
  apply Under.UnderMorphism.ext
  exact TopCat.toSSet.map_comp (TopCat.ofHom f.1) (TopCat.ofHom g.1)

theorem freeH_eq_of_homotopicRel {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {x : X} {y : Y} (f g : PtMapSet x y) (h : ContinuousMap.HomotopicRel f.1 g.1 {x}) :
    freeH.map (singMap f) = freeH.map (singMap g) := by
  obtain ⟨H⟩ := h
  exact freeH_eq_of_topHtpy (TopCat.ofHom f.1) (TopCat.ofHom g.1) f.2 g.2
    H.toHomotopy.toContinuousMap H.map_zero_left H.map_one_left
    (fun t => (H.eq_fst t rfl).trans f.2)

end StableAdams.LocalizedTwoSphere.LocalizationDegree
