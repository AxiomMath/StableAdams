module

public import StableAdams.AlgebraicTopology.Spectra.Symmetric.Realization.LevelHomeomorph
import StableAdams.AlgebraicTopology.Spectra.Symmetric.CGWH.SuspensionSpectrumMonoidal
import StableAdams.AlgebraicTopology.Spectra.Symmetric.Realization.SmashCoordinatesEquivariant
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory MonoidalCategory Opposite Simplicial Topology

namespace StableAdams.SectionedFibrationClassification.RealizedFreeSpectrumEquivariance

open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.RealizationPiZero StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra
open StableAdams.SectionedFibrationClassification.RealizedFreeZeroLevel StableAdams.SectionedFibrationClassification.RealizedFreeSpectrumHomeomorph
open StableAdams.SectionedFibrationClassification.PointedSingularMapping StableAdams.SectionedFibrationClassification.RealizedFreeZeroAction

theorem nativeHomeo_equivariant (n : ℕ) (K : PointedSSet.{0})
    (σ : FiniteBijection.mk n ⟶ FiniteBijection.mk n) (z : |(level n K).right|) :
    nativeHomeo n K (SSet.toTop.map (((SymSp.freeSpectrum 0).obj K).X.functor.map σ).right z) =
      ((TopSp.freeSpectrum 0).obj (realObj K)).X.functor.map σ (nativeHomeo n K z) := by
  rw [nativeHomeo_apply, nativeHomeo_apply, homeo_equivariant]
  generalize homeo n K z = w
  induction w using Quot.ind with
  | mk p =>
    exact (congrArg (fun g : TopSp.Sph n ⊗ realObj K ⟶ nativeLevel n K =>
      g (PtCGWH.sm (show _ × _ from p).1 (show _ × _ from p).2))
      (FreeSpectrumGeneratorEquivariance.SequentialToSymmetricSmash.genZero_equivariant n (realObj K) σ)).symm

end StableAdams.SectionedFibrationClassification.RealizedFreeSpectrumEquivariance
