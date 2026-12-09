module

public import StableAdams.AlgebraicTopology.Spectra.Symmetric.Realization.LevelHomeomorphAction
public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.Sphere.ConcatenationSimplex
import StableAdams.AlgebraicTopology.Spectra.Symmetric.CGWH.SuspensionSpectrumMonoidal
import StableAdams.AlgebraicTopology.Spectra.Symmetric.Realization.LevelHomeomorphEquivariant
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory MonoidalCategory Opposite Simplicial Topology

namespace StableAdams.SectionedFibrationClassification.RealizedFreeZeroCounitSequential

open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.RealizationPiZero StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra
open StableAdams.SectionedFibrationClassification.RealizedFreeZeroLevel StableAdams.SectionedFibrationClassification.RealizedFreeZeroCounit
open StableAdams.SectionedFibrationClassification.RealizedFreeSpectrumHomeomorph StableAdams.SectionedFibrationClassification.RealizedFreeSpectrumSphereAction
open StableAdams.SectionedFibrationClassification.RealizedFreeSpectrumEquivariance
open StableAdams.SectionedFibrationClassification.PointedSingularMapping

noncomputable def nativeSeqStructure (E : TopSp.TopSymSpectrum.{0}) (n : ℕ) :
    TopSp.Sph 1 ⊗ E.X.functor.obj (FiniteBijection.mk n) ⟶
      E.X.functor.obj (FiniteBijection.mk (n + 1)) :=
  TopSp.actionAt E 1 n ≫ E.X.functor.map (SymSp.ordCast n)

theorem nativeHomeo_index_natural {n m : ℕ} (K : PointedSSet.{0})
    (σ : FiniteBijection.mk n ⟶ FiniteBijection.mk m) (z : |(level n K).right|) :
    nativeHomeo m K
      (SSet.toTop.map (((SymSp.freeSpectrum 0).obj K).X.functor.map σ).right z) =
      ((TopSp.freeSpectrum 0).obj (realObj K)).X.functor.map σ (nativeHomeo n K z) := by
  have h : n = m := by simpa using Fintype.card_congr σ.toEquiv
  subst m
  exact nativeHomeo_equivariant n K σ z

theorem nativeHomeo_seqStructure (n : ℕ) (K : PointedSSet.{0})
    (z : |(SymSp.Sph 1 ⊗ level n K).right|) :
    nativeHomeo (n + 1) K
      (SSet.toTop.map (SymSp.seqStructure ((SymSp.freeSpectrum 0).obj K) n).right z) =
      nativeSeqStructure ((TopSp.freeSpectrum 0).obj (realObj K)) n (actionInputHomeo 1 n K z) := by
  rw [SymSp.seqStructure, Under.comp_right, CategoryTheory.Functor.map_comp, TopCat.comp_app,
    nativeHomeo_index_natural, nativeHomeo_action]
  rfl

theorem native_genZero_index_natural {n m : ℕ} (A : PtCGWH.{0})
    (σ : FiniteBijection.mk n ⟶ FiniteBijection.mk m) :
    TopSp.genZero n A ≫ ((TopSp.freeSpectrum 0).obj A).X.functor.map σ =
      (TopSp.sphereT.functor.map σ ▷ A) ≫ TopSp.genZero m A := by
  have h : n = m := by simpa using Fintype.card_congr σ.toEquiv
  subst m
  exact FreeSpectrumGeneratorEquivariance.SequentialToSymmetricSmash.genZero_equivariant n A σ

theorem nativeSeqStructure_gen (n : ℕ) (A : PtCGWH.{0})
    (c : TopSp.Sph 1) (d : TopSp.Sph n) (a : A) :
    nativeSeqStructure ((TopSp.freeSpectrum 0).obj A) n
      (PtCGWH.sm c (TopSp.genZero n A (PtCGWH.sm d a))) =
      TopSp.genZero (n + 1) A
        (PtCGWH.sm (TopSp.powReindex PtCGWH.circle (SymSp.ordCast n).toEquiv
          (SphereConcatenationCoherence.nativeAppend 1 n (PtCGWH.sm c d))) a) := by
  have ha := congrArg (fun f : TopSp.Sph 1 ⊗ (TopSp.Sph n ⊗ A) ⟶
    ((TopSp.freeSpectrum 0).obj A).X.functor.obj (FiniteBijection.mk (1 + n)) =>
      f (PtCGWH.sm c (PtCGWH.sm d a))) (native_genZero_action_all 1 n A)
  have hn := congrArg (fun f : TopSp.Sph (1 + n) ⊗ A ⟶
    ((TopSp.freeSpectrum 0).obj A).X.functor.obj (FiniteBijection.mk (n + 1)) =>
      f (PtCGWH.sm (SphereConcatenationCoherence.nativeAppend 1 n (PtCGWH.sm c d)) a))
    (native_genZero_index_natural A (SymSp.ordCast n))
  exact (congrArg (((TopSp.freeSpectrum 0).obj A).X.functor.map (SymSp.ordCast n)) ha).trans hn

end StableAdams.SectionedFibrationClassification.RealizedFreeZeroCounitSequential
