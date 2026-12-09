module

public import StableAdams.AlgebraicTopology.Spectra.Symmetric.SphereSpectrum.SegalSphere
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory MonoidalCategory Opposite Simplicial
set_option maxHeartbeats 600000
noncomputable section
namespace StableAdams.EilenbergMacLanePiZero
open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymSp StableAdams.SectionedFibrationClassification.SymStab
open StableAdams.ConnectiveComplexKTheory.HZ StableAdams.ConnectiveComplexKTheory.HZ.Classify
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.PtSSet StableAdams.SegalSphereSpectrum.SphereCells

def sphereZeroClass : (piSeq 0).obj (𝟙_ SymmetricSpectrum) :=
  zeroClass symSphere (pt0 (RealizationPiZero.vertex (sym0One (op ⦋0⦌))))

theorem segal_sphereClass :
    (Spectrum.stableHomotopyGroupMap segalSymIso.hom 0).hom sphereClass = sphereZeroClass := by
  unfold sphereClass sphereZeroClass
  rw [stableHomotopyGroupMap_zeroClass]
  congr 1
  refine (based_pt0 _ _ _).trans ?_
  congr 1
  have h := (RealizationPiZero.vertex_naturality
    (toSSet.map (segalSymIso.hom.f 0)) sphereVertex).symm
  refine h.trans ?_
  congr 1

theorem sphereZeroClass_normalized : symSpherePiZeroEquiv sphereZeroClass = 1 := by
  rw [← segal_sphereClass]
  change spherePiZeroEquiv
    ((symSphereStableIso 0).addCommGroupIsoToAddEquiv.symm
      ((symSphereStableIso 0).addCommGroupIsoToAddEquiv sphereClass)) = 1
  rw [AddEquiv.symm_apply_apply, spherePiZeroEquiv_sphereClass]

theorem zeroClass_vertex_map {E E' : Spectrum.{0}} (g : E ⟶ E')
    (x : (toSSet.obj (E.E 0)) _⦋0⦌) :
    (Spectrum.stableHomotopyGroupMap g 0).hom (zeroClass E (pt0 (RealizationPiZero.vertex x))) =
      zeroClass E' (pt0 (RealizationPiZero.vertex ((toSSet.map (g.f 0)).app _ x))) := by
  rw [stableHomotopyGroupMap_zeroClass]
  congr 1
  refine (based_pt0 _ _ _).trans ?_
  exact congrArg pt0 (RealizationPiZero.vertex_naturality (toSSet.map (g.f 0)) x).symm

end StableAdams.EilenbergMacLanePiZero
