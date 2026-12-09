module

public import StableAdams.Topology.CWComplex.HomotopyType.SequentialColimit
public import StableAdams.Topology.Category.CGWH.Pointed.SmashPowerRecursion
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.CGWH.SuspensionSpectrum
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory MonoidalCategory Topology

universe u

namespace StableAdams.SectionedFibrationClassification.RealizedFreeZeroLevelEquivalence

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra
open StableAdams.GammaSpaceHomotopyTheory StableAdams.SectionedFibrationClassification.PtCGWH StableAdams.SectionedFibrationClassification.RealizedSmashPower
open StableAdams.ArithmeticFractureSquare StableAdams.ArithmeticFractureSquare.NDR StableAdams.ArithmeticFractureSquare.Telescope StableAdams.ArithmeticFractureSquare.CWHEP

def basedHomeo {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    {x₀ : X} {y₀ : Y} (e : X ≃ₜ Y) (he : e x₀ = y₀) :
    BasedHomotopyEquiv X Y x₀ y₀ :=
  he ▸ CWCat.basedOfHomeomorph e x₀

noncomputable def genHomeo (n : ℕ) (A : PtCGWH.{0}) :
    ((TopSp.Sph.{0} n ⊗ A : PtCGWH.{0}) : Type) ≃ₜ
      ((TopSp.freeSpectrum 0).obj A).X.functor.obj (FiniteBijection.mk n) :=
  homeoOfIso (TopSp.freeZeroLevelIso n A).symm

theorem genHomeo_apply (n : ℕ) (A : PtCGWH.{0}) (z : (TopSp.Sph.{0} n ⊗ A : PtCGWH.{0})) :
    genHomeo n A z = TopSp.genZero n A z := by
  change (TopSp.freeZeroLevelIso n A).inv z = _
  rw [TopSp.genZero_eq]

end StableAdams.SectionedFibrationClassification.RealizedFreeZeroLevelEquivalence
