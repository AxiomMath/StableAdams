module

import all TauCeti.Topology.Homotopy.GenLoop.Map
public import StableAdams.AlgebraicTopology.Localization.Sphere.TwoSphere.Basic
public import StableAdams.Topology.Compactness.CompactlyGenerated.IsGeneratedBy
public import StableAdams.Topology.Category.CGWH.Smash.Iterated.Flattening
public import StableAdams.Topology.Category.CGWH.OrbitQuotient
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.SphereSpectrum.RealizedLevels
public import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Topology
open scoped Topology.Homotopy
open StableAdams.SectionedFibrationClassification
open StableAdams.ArithmeticFractureSquare.Serre StableAdams.ArithmeticFractureSquare.CompactTest StableAdams.ArithmeticFractureSquare.SphereDegree StableAdams.ArithmeticFractureSquare.Telescope
open StableAdams.ArithmeticFractureSquare.LocalizationCalculus
open TauCeti
open StableAdams.SectionedFibrationClassification.SymSp

noncomputable section

namespace StableAdams.LocalizedTwoSphere.TwoSphereAdamsDegree

abbrev rankOneH2 (R : Type) [CommRing R] (A : PtCGWH.{0}) : ModuleCat.{0} R :=
  ((singularChains R).obj (TopCat.of A)).homology 2

abbrev rankOneH2Map (R : Type) [CommRing R] {A B : PtCGWH.{0}} (f : A ⟶ B) :
    rankOneH2 R A ⟶ rankOneH2 R B :=
  SSet.homologyMap (TopCat.toSSet.map (TopCat.ofHom f.toFun)) (ModuleCat.of R R) 2

theorem rankOneH2Map_comp (R : Type) [CommRing R] {A B D : PtCGWH.{0}}
    (f : A ⟶ B) (g : B ⟶ D) :
    rankOneH2Map R (f ≫ g) = rankOneH2Map R f ≫ rankOneH2Map R g := by
  unfold rankOneH2Map
  change SSet.homologyMap (TopCat.toSSet.map (TopCat.ofHom f.toFun ≫ TopCat.ofHom g.toFun))
    (ModuleCat.of R R) 2 = _
  rw [Functor.map_comp, SSet.homologyMap_comp]
  rfl

theorem originalSphere_basedHomotopic_of_pi2 {B : PtCGWH.{0}}
    (f g : originalSphere ⟶ B)
    (h : HomotopyGroup.map f.toFun f.map_pt (⟦tautLoop 2⟧ : HomotopyGroup (Fin 2)
        originalSphere originalSphere.pt) =
      HomotopyGroup.map g.toFun g.map_pt (⟦tautLoop 2⟧ : HomotopyGroup (Fin 2)
        originalSphere originalSphere.pt)) :
    f.toFun.HomotopicRel g.toFun {originalSphere.pt} := by
  let a : PtMapSet (sphereBase 2) B.pt := ⟨f.toFun, f.map_pt⟩
  let b : PtMapSet (sphereBase 2) B.pt := ⟨g.toFun, g.map_pt⟩
  apply (joined_iff_homotopicRel.{0} a b).1
  have eqClass : ZerothHomotopy.mk (ptMk.{0} a) = ZerothHomotopy.mk (ptMk.{0} b) := by
    apply (sphereComponentsEquiv.{0} 2 B.pt).injective
    rw [sphereComponentsEquiv_mk, sphereComponentsEquiv_mk]
    exact h
  exact Quotient.exact eqClass

end StableAdams.LocalizedTwoSphere.TwoSphereAdamsDegree
