module

public import StableAdams.AlgebraicTopology.Spectra.Symmetric.Free.StableClass.LoopComponents
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.Free.StableClass.AdjunctVertex
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite Simplicial

set_option maxHeartbeats 600000

noncomputable section

namespace StableAdams.EilenbergMacLanePiZero

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymSp StableAdams.SectionedFibrationClassification.SymStab
open StableAdams.SectionedFibrationClassification.SymSp.ProjLevel StableAdams.ConnectiveComplexKTheory.SymStab StableAdams.ConnectiveComplexKTheory.SymStab.Qs
open StableAdams.GammaSpaceHomotopyTheory

attribute [-instance] CategoryTheory.catToReflQuiver

theorem phiG_vertex_value (n : ℕ) (K : PointedSSet.{0}) (E : SymmetricSpectrum)
    (f : (freeSpectrum n).obj K ⟶ E) :
    ((phiG n K).hom.app E).right.app (op ⦋0⦌)
      (vtxOf ((freeSpectrum n).obj K) E ((eUnit ((freeSpectrum n).obj K)).hom ≫ f)) =
    vertU (curry ((ρ_ K).hom ≫ (freeSpectrumAdj n).homEquiv K E f)) := by
  have h := congrArg vertU (phiG_vertex n K E f)
  rw [vert_fromUnit] at h
  exact h

theorem derivedSphereEquiv_vertex (n m : ℕ) (E : SymmetricSpectrum)
    (f : (freeSpectrum n).obj (sphK m (𝟙_ PointedSSet.{0})) ⟶ E) :
    derivedSphereEquiv n m E
      (SSet.π₀.mk (vtxOf _ E ((eUnit _).hom ≫ f))) =
    SSet.mapπ₀ (PtSSet.toSSet.map (Th m ((evSpectrum n).obj E)))
      (SSet.π₀.mk (vertU (spherePoint m ((evSpectrum n).obj E)
        ((freeSpectrumAdj n).homEquiv _ E f)))) := by
  dsimp only [derivedSphereEquiv, derivedShiftEquiv, Equiv.trans_apply,
    mapπ₀Equiv, underIsoRight, Equiv.coe_fn_mk]
  erw [SSet.mapπ₀_mk, SSet.mapπ₀_mk]
  have h := phiG_vertex_value n (sphK m (𝟙_ PointedSSet.{0})) E f
  erw [h]
  rfl

theorem derivedSphereHGEquiv_vertex (n m : ℕ) (E : SymmetricSpectrum)
    (hK : IsLevelKan E)
    (f : (freeSpectrum n).obj (sphK m (𝟙_ PointedSSet.{0})) ⟶ E) :
    derivedSphereHGEquiv n m hK
      (SSet.π₀.mk (vtxOf _ E ((eUnit _).hom ≫ f))) =
    zerothIterLoopEquiv m (OmegaSpectrumReplacement.rp ((forgetSeq.obj E).E n))
      (loopComponents m ((forgetSeq.obj E).E n)
        (SSet.mapπ₀ (PtSSet.toSSet.map (Th m ((evSpectrum n).obj E)))
          (SSet.π₀.mk (vertU (spherePoint m ((evSpectrum n).obj E)
            ((freeSpectrumAdj n).homEquiv _ E f)))))) := by
  dsimp only [derivedSphereHGEquiv, derivedSphereSingEquiv, Equiv.trans_apply,
    Equiv.ofBijective_apply]
  rw [derivedSphereEquiv_vertex]
  rfl

end StableAdams.EilenbergMacLanePiZero
