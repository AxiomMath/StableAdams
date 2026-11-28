module

public import StableAdams.AlgebraicTopology.AdamsConjecture.LocalizedBGL.Grading.Basic
public import StableAdams.AlgebraicTopology.AdamsConjecture.ComparisonZigzag.ThreeRows
public import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.PLocalization.Basic
public import StableAdams.AlgebraicTopology.Spectra.Sequential.StableHomotopyGroup.Basic
import StableAdams.AlgebraicTopology.GammaSpace.Graded.ComponentRank
import StableAdams.AlgebraicTopology.Hurewicz.Whitehead.FiniteRange
import StableAdams.AlgebraicTopology.AdamsConjecture.LocalizedBGL.Grading.HigherHomologyComparison
import StableAdams.AlgebraicTopology.AdamsConjecture.LocalizedBGL.Grading.HigherHomotopy
import StableAdams.AlgebraicTopology.GammaSpace.MappingTorus.StableHomotopy.PositiveLevelEquiv
import StableAdams.AlgebraicTopology.AdamsConjecture.LocalizedBGL.Grading.RealizationHomologyComparison
import StableAdams.AlgebraicTopology.GammaSpace.SegalSpectrum.PositiveOmegaSpectrum
import StableAdams.AlgebraicTopology.GammaSpace.Connectivity.SimplyConnected
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Stable degree one of the literal localized GL zero spectrum

The actual level-two grading map is an integral homology comparison through
three with an epimorphism in four. Finite Whitehead and the actual grading
level's π₃ vanishing give source π₃ vanishing, then the ordered stable map.
-/

open CategoryTheory StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.Spectrum StableAdams.GammaSpaceHomotopyTheory.SegalSpectrification
open StableAdams.ConnectiveComplexKTheory.GammaConnectivity StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections
open StableAdams.ArithmeticFractureSquare.RigidReedyU StableAdams.ArithmeticFractureSquare.RigidReedyU.PLoc
open StableAdams.AlgebraicPermutativeCategories.FullDomain StableAdams.EtaleHomotopyType.RigidNerveEtaleComparison StableAdams.ArithmeticFractureSquare.ModP.Et
open StableAdams.ArithmeticFractureSquare.AbelianPresentation
open scoped Topology.Homotopy
noncomputable section
set_option autoImplicit false
namespace StableAdams.ArithmeticFractureSquare.ClassicalAdams.SegalInterval

/-- The literal realized level-two grading map is bijective on π₃ at every point. -/
theorem localizedGL_zero_gradingLevelTwo_piThree_bijective
    (p : ℕ) [Fact p.Prime] (eT : Vtx (singularAnalyticRealization (𝟭 SSet.{0})))
    (x : SSet.toTop.obj (PtSSet.toSSet.obj
      ((componentwisePLocalization p (glDiskRigidSections (singularAnalyticRealization (𝟭 SSet.{0})) eT)).X.zeroGamma.nabla.E 2))) :
    Function.Bijective (HomotopyGroup.map (N := Fin 3)
      (SSet.toTop.map (PtSSet.toSSet.map (GammaSpace.nablaLevelMap
        (gradingHom (componentwisePLocalization p (glDiskRigidSections (singularAnalyticRealization (𝟭 SSet.{0})) eT)).X.zeroGraded) 2))).hom
      (rfl : (SSet.toTop.map (PtSSet.toSSet.map (GammaSpace.nablaLevelMap
        (gradingHom (componentwisePLocalization p (glDiskRigidSections (singularAnalyticRealization (𝟭 SSet.{0})) eT)).X.zeroGraded) 2))).hom x =
          (SSet.toTop.map (PtSSet.toSSet.map (GammaSpace.nablaLevelMap
            (gradingHom (componentwisePLocalization p (glDiskRigidSections (singularAnalyticRealization (𝟭 SSet.{0})) eT)).X.zeroGraded) 2))).hom x)) := by
  let G := (componentwisePLocalization p (glDiskRigidSections (singularAnalyticRealization (𝟭 SSet.{0})) eT)).X.zeroGraded
  let f := PtSSet.toSSet.map (GammaSpace.nablaLevelMap (gradingHom G) 2)
  let _ := pathConnectedSpace_nablaLevel G.E 1
  let _ := pathConnectedSpace_nablaLevel gradingGamma.{1} 1
  change Function.Bijective (HomotopyGroup.map (N := Fin 3)
    (SSet.toTop.map f).hom (rfl : (SSet.toTop.map f).hom x = (SSet.toTop.map f).hom x))
  apply bijective_homotopyMap_of_finite_homologyU (SSet.toTop.map f).hom
    (nablaLevel_pi1_subsingleton_at G.E 0)
    (nablaLevel_pi1_subsingleton_at gradingGamma.{1} 0) 3 (by omega) ?_ ?_ 3 (by omega) x
  · intro i hi
    exact realization_homology_isIso f KZ.{1} i
      (localizedGL_zero_gradingNabla_higher_homology_isIso p eT KZ.{1} 1 i hi)
  · exact realization_homology_epi f KZ.{1} 4
      (localizedGL_zero_gradingNabla_higher_homology_epi p eT KZ.{1} 1)

/-- Every basepoint of the actual localized GL second level has trivial π₃. -/
theorem localizedGL_zero_levelTwo_piThree_subsingleton
    (p : ℕ) [Fact p.Prime] (eT : Vtx (singularAnalyticRealization (𝟭 SSet.{0})))
    (x : SSet.toTop.obj (PtSSet.toSSet.obj
      ((componentwisePLocalization p (glDiskRigidSections (singularAnalyticRealization (𝟭 SSet.{0})) eT)).X.zeroGamma.nabla.E 2))) :
    Subsingleton (HomotopyGroup (Fin 3)
      (SSet.toTop.obj (PtSSet.toSSet.obj
        ((componentwisePLocalization p (glDiskRigidSections (singularAnalyticRealization (𝟭 SSet.{0})) eT)).X.zeroGamma.nabla.E 2))) x) := by
  let f := (SSet.toTop.map (PtSSet.toSSet.map (GammaSpace.nablaLevelMap
    (gradingHom (componentwisePLocalization p (glDiskRigidSections (singularAnalyticRealization (𝟭 SSet.{0})) eT)).X.zeroGraded) 2))).hom
  have ht := gradingGamma_nabla_higher_homotopy.{1} 2 2 (by omega) (by omega) (f x)
  refine ⟨fun a b => (localizedGL_zero_gradingLevelTwo_piThree_bijective p eT x).injective ?_⟩
  exact ht.elim _ _

/-- Stable degree one vanishes in the literal localized GL zero spectrum. -/
theorem localizedGL_zero_stableOne_subsingleton
    (p : ℕ) [Fact p.Prime] (eT : Vtx (singularAnalyticRealization (𝟭 SSet.{0}))) :
    Subsingleton
      ((componentwisePLocalization p (glDiskRigidSections (singularAnalyticRealization (𝟭 SSet.{0})) eT)).X.zeroGamma.nabla.stableHomotopyGroup 1) := by
  let B := (componentwisePLocalization p (glDiskRigidSections (singularAnalyticRealization (𝟭 SSet.{0})) eT)).X.zeroGamma
  let _ := localizedGL_zero_levelTwo_piThree_subsingleton p eT (B.nabla.rb 2)
  let e := positiveLevelOrderedEquiv B.nabla
    (nabla_isPositiveOmegaSpectrum B (localizedGL_zero_isSpecial p eT)) 2 2 (by omega)
  exact e.symm.injective.subsingleton

end StableAdams.ArithmeticFractureSquare.ClassicalAdams.SegalInterval
