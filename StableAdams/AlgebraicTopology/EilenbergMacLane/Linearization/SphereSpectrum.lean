module

public import StableAdams.Algebra.Category.ModuleCat.ReducedFree.FiniteBasisNaturality
public import StableAdams.AlgebraicTopology.EilenbergMacLane.Linearization.SequentialSpectrum
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.SphereSpectrum.SegalSphere
import StableAdams.AlgebraicTopology.Completion.AffineResolution.ReducedFreeProduct
import StableAdams.AlgebraicTopology.Spectra.Sequential.MayerVietoris.DirectedSystemTransitions
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Simplicial

noncomputable section

namespace StableAdams.EilenbergMacLaneRingSpectrum

open StableAdams.ArithmeticFractureSquare.ReducedFree StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.MonoidGamma
open StableAdams.SegalSphereSpectrum.SphereCells

variable (R : Type) [CommRing R]

def segalLinearLevelIso (n : ℕ) :
    (linearSpectrum R segalSphere).E n ≅ (gammaSpace R).nabla.E n :=
  NatIso.ofComponents (fun m ↦ finiteVecPointedIso R ((sphere n).obj m))
    (fun {m m'} θ ↦ (finiteVecNatIso R).hom.naturality ((sphere n).map θ))

theorem segalLinear_structure (n : ℕ) :
    (linearSpectrum R segalSphere).σ n ≫ (segalLinearLevelIso R (n + 1)).hom =
      PtSSet.smashMap (𝟙 ptCircle) (segalLinearLevelIso R n).hom ≫
        (gammaSpace R).nabla.σ n := by
  apply NatTrans.ext
  funext m
  apply PointedSmash.hom_ext
  intro c a
  have h :
      (finiteToVec R ((sphere (n + 1)).obj m)).comp
        ((Lmap ((segalSphere.σ n).app m)).comp
          (Lmap (smashSlice (ptCircle.obj m) ((segalSphere.E n).obj m) c))) =
      (finitePush R (FinPt.smashLeft (circle.obj m) c.down ((sphere n).obj m))).comp
        (finiteToVec R ((sphere n).obj m)) := by
    apply Lmod_ext
    intro x
    rcases x with ⟨x⟩
    change finiteToVec R ((sphere (n + 1)).obj m)
        (Lmap ((segalSphere.σ n).app m)
          (Lmap (smashSlice (ptCircle.obj m) ((segalSphere.E n).obj m) c)
            (e (ULift.up x)))) =
      finitePush R (FinPt.smashLeft (circle.obj m) c.down ((sphere n).obj m))
        (finiteToVec R ((sphere n).obj m) (e (ULift.up x)))
    erw [Lmap_e, Lmap_e]
    change finiteToVec R ((sphere (n + 1)).obj m)
        (e (ULift.up (FinPt.smashPair c.down x))) =
      finitePush R (FinPt.smashLeft (circle.obj m) c.down ((sphere n).obj m))
        (finiteToVec R ((sphere n).obj m) (e (ULift.up x)))
    erw [finiteToVec_e, finiteToVec_e, finitePush_delta]
    rfl
  exact LinearMap.congr_fun h a

def segalLinearMap : linearSpectrum R segalSphere ⟶ (gammaSpace R).nabla where
  f n := (segalLinearLevelIso R n).hom
  comm := segalLinear_structure R

instance segalLinearMap_isIso : IsIso (segalLinearMap R) :=
  StablePushoutMayerVietoris.isIso_of_level _ (fun n ↦ (segalLinearLevelIso R n).isIso_hom)

def segalLinearIso : linearSpectrum R segalSphere ≅ (gammaSpace R).nabla :=
  asIso (segalLinearMap R)

end StableAdams.EilenbergMacLaneRingSpectrum
