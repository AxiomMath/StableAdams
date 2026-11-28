module

public import StableAdams.Topology.Homotopy.Suspension.OpenEquatorHomotopyEquiv
public import TauCeti.AlgebraicTopology.Singular.MayerVietoris.Reduced
public import TauCeti.AlgebraicTopology.Singular.Homotopy.Invariance
public import Mathlib.Tactic.Linter.HaveILetI
public import StableAdams.Topology.Homotopy.Suspension.UpperPoleContraction

@[expose] public section

open CategoryTheory AlgebraicTopology TauCeti StableAdams.ArithmeticFractureSquare.SuspensionSmash

noncomputable section

namespace StableAdams.SuspendedPowerMapDegree

variable {G G' : Type} [TopologicalSpace G] [TopologicalSpace G'] [One G] [One G']

def suspContinuousMap (f : C(G, G')) : C(Susp G, Susp G') :=
  ⟨suspLabelMap f, continuous_suspLabelMap f.continuous⟩

omit [TopologicalSpace G] [One G] in
theorem upperLower_cover :
    upperPoleNeighborhood (G := G) ∪ lowerPoleNeighborhood = Set.univ := by
  rw [Set.union_comm]
  exact poleNeighborhoods_cover

def suspensionConnectingIso :
    ((singularHomologyFunctor (ModuleCat ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj (TopCat.of (Susp G)) ≅
      (reducedSingularHomologyFunctor (ModuleCat.of ℤ ℤ) 1).obj
        (TopCat.of (openEquator (G := G))) := by
  letI := contractible_upperPoleNeighborhood (G := G)
  letI := contractible_lowerPoleNeighborhood (G := G)
  refine @asIso _ _ _ _ (TopCat.reducedMayerVietorisδ (ModuleCat.of ℤ ℤ)
    (X := TopCat.of (Susp G)) (U := upperPoleNeighborhood (G := G))
    (V := lowerPoleNeighborhood (G := G))
    (isOpen_upperPoleNeighborhood (G := G)) (isOpen_lowerPoleNeighborhood (G := G))
    (upperLower_cover (G := G)) 1) ?_
  exact TopCat.isIso_reducedMayerVietorisδ_of_contractible (ModuleCat.of ℤ ℤ)
    (X := TopCat.of (Susp G)) (U := upperPoleNeighborhood (G := G))
    (V := lowerPoleNeighborhood (G := G))
    (isOpen_upperPoleNeighborhood (G := G)) (isOpen_lowerPoleNeighborhood (G := G))
    (upperLower_cover (G := G)) 1

def suspensionSecondHomologyIso :
    ((singularHomologyFunctor (ModuleCat ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj (TopCat.of (Susp G)) ≅
      ((singularHomologyFunctor (ModuleCat ℤ) 1).obj (ModuleCat.of ℤ ℤ)).obj (TopCat.of G) :=
  suspensionConnectingIso ≪≫
    (reducedSingularHomologySuccIso (ModuleCat.of ℤ ℤ) 0).app _ ≪≫
    openEquatorHomotopyEquiv.singularHomologyIso (ModuleCat.of ℤ ℤ) 1

def equatorContinuousMap (f : C(G, G')) :
    C(openEquator (G := G), openEquator (G := G')) :=
  ⟨openEquatorLabelMap f, continuous_openEquatorLabelMap f.continuous⟩

omit [One G] [One G'] in
theorem equator_projection_natural (f : C(G, G')) :
    openEquatorHomotopyEquiv.toFun.comp (equatorContinuousMap f) =
      f.comp openEquatorHomotopyEquiv.toFun := by
  apply ContinuousMap.ext
  exact openEquatorHomotopyEquiv_label_natural f

theorem suspensionConnectingIso_naturality (f : C(G, G')) :
    (suspensionConnectingIso (G := G)).hom ≫
        (reducedSingularHomologyFunctor (ModuleCat.of ℤ ℤ) 1).map
          (TopCat.ofHom (equatorContinuousMap f)) =
      ((singularHomologyFunctor (ModuleCat ℤ) 2).obj (ModuleCat.of ℤ ℤ)).map
        (TopCat.ofHom (suspContinuousMap f)) ≫
          (suspensionConnectingIso (G := G')).hom := by
  have hu : Set.MapsTo (suspContinuousMap f) upperPoleNeighborhood upperPoleNeighborhood := by
    intro x hx
    change 0 < (suspHeight (suspLabelMap f x) : ℝ)
    rwa [suspHeight_suspLabelMap]
  have hl : Set.MapsTo (suspContinuousMap f) lowerPoleNeighborhood lowerPoleNeighborhood := by
    intro x hx
    change (suspHeight (suspLabelMap f x) : ℝ) < 1
    rwa [suspHeight_suspLabelMap]
  exact TopCat.reducedMayerVietorisδ_naturality (ModuleCat.of ℤ ℤ)
    isOpen_upperPoleNeighborhood isOpen_lowerPoleNeighborhood upperLower_cover
    isOpen_upperPoleNeighborhood isOpen_lowerPoleNeighborhood upperLower_cover
    (TopCat.ofHom (suspContinuousMap f)) hu hl 1

theorem suspensionSecondHomologyIso_naturality (f : C(G, G')) :
    (suspensionSecondHomologyIso (G := G)).hom ≫
        ((singularHomologyFunctor (ModuleCat ℤ) 1).obj (ModuleCat.of ℤ ℤ)).map
          (TopCat.ofHom f) =
      ((singularHomologyFunctor (ModuleCat ℤ) 2).obj (ModuleCat.of ℤ ℤ)).map
        (TopCat.ofHom (suspContinuousMap f)) ≫
          (suspensionSecondHomologyIso (G := G')).hom := by
  let H := (singularHomologyFunctor (ModuleCat ℤ) 1).obj (ModuleCat.of ℤ ℤ)
  have he : H.map (TopCat.ofHom openEquatorHomotopyEquiv.toFun) ≫ H.map (TopCat.ofHom f) =
      H.map (TopCat.ofHom (equatorContinuousMap f)) ≫
        H.map (TopCat.ofHom openEquatorHomotopyEquiv.toFun) := by
    rw [← H.map_comp, ← H.map_comp]
    exact congrArg H.map (congrArg TopCat.ofHom (equator_projection_natural f).symm)
  have hr := (reducedSingularHomologySuccIso (ModuleCat.of ℤ ℤ) 0).hom.naturality
    (TopCat.ofHom (equatorContinuousMap f))
  change (suspensionConnectingIso.hom ≫ _ ≫ _) ≫ _ = _ ≫ suspensionConnectingIso.hom ≫ _ ≫ _
  simp only [Category.assoc, ContinuousMap.HomotopyEquiv.singularHomologyIso_hom]
  change suspensionConnectingIso.hom ≫ _ ≫ H.map _ ≫ H.map _ = _
  rw [he]
  change suspensionConnectingIso.hom ≫ (reducedSingularHomologySuccIso _ 0).hom.app _ ≫
    H.map _ ≫ H.map _ = _
  rw [← Category.assoc _ (H.map _) (H.map _), ← hr, Category.assoc,
    ← Category.assoc, suspensionConnectingIso_naturality, Category.assoc]
  rfl

end StableAdams.SuspendedPowerMapDegree
