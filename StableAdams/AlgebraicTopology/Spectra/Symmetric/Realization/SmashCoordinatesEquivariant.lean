module

public import StableAdams.AlgebraicTopology.Spectra.Symmetric.Realization.SmashCoordinates
import StableAdams.AlgebraicTopology.Spectra.Symmetric.SuspensionSpectrum.LevelsEquivariant
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory MonoidalCategory MonoidalClosed Opposite Simplicial Topology

namespace StableAdams.SectionedFibrationClassification.RealizedFreeZeroAction

open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.RealizationPiZero StableAdams.GammaSpaceHomotopyTheory.PtSSet
open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.PtCGWH StableAdams.SectionedFibrationClassification.RealizedSmashPower
open StableAdams.SectionedFibrationClassification.RealizedFreeZeroLevel

noncomputable def nativePerm (n : ℕ) (K : PointedSSet.{0})
    (σ : FiniteBijection.mk n ⟶ FiniteBijection.mk n) :
    C(TopSmash (TopSp.Sph.{0} n).pt (base K), TopSmash (TopSp.Sph.{0} n).pt (base K)) :=
  ⟨TopSmash.map (PtCGWH.Hom.toFun (TopSp.powReindex PtCGWH.circle σ.toEquiv))
      (ContinuousMap.id _) (PtCGWH.map_pt' _) rfl,
    TopSmash.continuous_map _ _ _ _⟩

set_option maxHeartbeats 1000000 in
theorem homeo_equivariant (n : ℕ) (K : PointedSSet.{0})
    (σ : FiniteBijection.mk n ⟶ FiniteBijection.mk n) (z : |(level n K).right|) :
    homeo n K (SSet.toTop.map (((SymSp.freeSpectrum 0).obj K).X.functor.map σ).right z) =
      nativePerm n K σ (homeo n K z) := by
  apply induction_on n K z
  intro k c a t
  rw [simplex_naturality]
  have h := congrArg (fun g : SymSp.Sph n ⊗ K ⟶ level n K =>
    g.right.app (op ⦋k⦌) (PointedSSet.smashMk c a)) (FreeSpectrumGeneratorEquivariance.PontryaginThomDegree.genZero_equivariant n K σ)
  change (((SymSp.freeSpectrum 0).obj K).X.functor.map σ).right.app (op ⦋k⦌)
      ((SymSp.genZero n K).right.app (op ⦋k⦌) (PointedSSet.smashMk c a)) =
    (SymSp.genZero n K).right.app (op ⦋k⦌)
      ((SymmetricSequence.sphere.functor.map σ ▷ K).right.app (op ⦋k⦌)
        (PointedSSet.smashMk c a)) at h
  rw [h]
  erw [PointedSSet.whiskerRight_app_smashMk, homeo_gen_simplex, homeo_gen_simplex]
  change TopSmash.mk (kpair (portSphereLevelHomeo n
    (simplex ((PointedSSet.circle.smashPowReindex σ.toEquiv).right.app _ c) t)) _) = _
  rw [← simplex_naturality, portSphereLevelHomeo_reindex]
  rfl

end StableAdams.SectionedFibrationClassification.RealizedFreeZeroAction
