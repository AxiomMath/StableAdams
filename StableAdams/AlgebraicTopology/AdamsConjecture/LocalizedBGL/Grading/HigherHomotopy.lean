module

public import StableAdams.AlgebraicTopology.AdamsConjecture.LocalizedBGL.Grading.Basic
public import StableAdams.AlgebraicTopology.Spectra.Sequential.StableHomotopyGroup.Basic
import Mathlib.Algebra.Category.Grp.Zero
import StableAdams.AlgebraicTopology.AdamsConjecture.LocalizedBGL.Grading.UniverseLift
import StableAdams.AlgebraicTopology.GammaSpace.MappingTorus.StableHomotopy.PositiveLevelEquiv
import StableAdams.AlgebraicTopology.GammaSpace.SegalSpectrum.PositiveOmegaSpectrum
import StableAdams.AlgebraicTopology.GammaSpace.Connectivity.SimplyConnected
import StableAdams.AlgebraicTopology.EilenbergMacLane.GroupCompletion.StableEquivalence
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Higher homotopy of the actual lifted grading levels

The positive stable calculation for the natural-number Γ-space implies
higher-than-level homotopy vanishing. The concrete realization homeomorphism
and path transport carry this calculation to the lifted grading target.
-/

open CategoryTheory Limits StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.Spectrum StableAdams.GammaSpaceHomotopyTheory.PtSSet StableAdams.GammaSpaceHomotopyTheory.SegalSpectrification
open StableAdams.ConnectiveComplexKTheory.GammaConnectivity StableAdams.ConnectiveComplexKTheory.HZ
open TauCeti
open scoped Topology.Homotopy
noncomputable section
universe u
set_option autoImplicit false
namespace StableAdams.ArithmeticFractureSquare.ClassicalAdams.SegalInterval

/-- The natural-number Γ-space has no homotopy above its positive level degree. -/
theorem natGamma_nabla_higher_homotopy (n k : ℕ) (hn : 1 ≤ n) (hk : n < k + 1) :
    Subsingleton (HomotopyGroup (Fin (k + 1))
      (SSet.toTop.obj (toSSet.obj (natGammaSpace.nabla.E n))) (natGammaSpace.nabla.rb n)) := by
  let e := positiveLevelOrderedEquiv natGammaSpace.nabla
    (nabla_isPositiveOmegaSpectrum natGammaSpace natGammaSpace_isSpecial) n k hn
  have hq : 0 < StableAdams.LevelToStableHomotopyGroup.orderedDegree n (k + 1) := by
    change 0 < (k + 1 : ℤ) - n
    omega
  have := AddCommGrpCat.isZero_iff_subsingleton.mp
    (isZero_stableHomotopyGroup_HN_of_pos _ hq)
  exact (e.injective.subsingleton : Subsingleton (Additive _))

/-- Higher-than-level homotopy vanishes at every point of a positive natural-number level. -/
theorem natGamma_nabla_higher_homotopy_at (n k : ℕ) (hn : 1 ≤ n) (hk : n < k + 1)
    (x : SSet.toTop.obj (toSSet.obj (natGammaSpace.nabla.E n))) :
    Subsingleton (HomotopyGroup (Fin (k + 1))
      (SSet.toTop.obj (toSSet.obj (natGammaSpace.nabla.E n))) x) := by
  have := pathConnectedSpace_nablaLevel natGammaSpace (n - 1)
  have hlevel : n - 1 + 1 = n := by omega
  rw [hlevel] at this
  let _ : PathConnectedSpace
      (SSet.toTop.obj (toSSet.obj (natGammaSpace.nabla.E n))) := this
  let _ := natGamma_nabla_higher_homotopy n k hn hk
  exact (homotopyGroupEquivOfPath
    (PathConnectedSpace.somePath x (natGammaSpace.nabla.rb n))).injective.subsingleton

/-- The literal lifted grading realization has no homotopy above its positive level degree. -/
theorem gradingGamma_nabla_higher_homotopy (n k : ℕ) (hn : 1 ≤ n) (hk : n < k + 1)
    (x : SSet.toTop.obj (toSSet.obj (gradingGamma.{u}.nabla.E n))) :
    Subsingleton (HomotopyGroup (Fin (k + 1))
      (SSet.toTop.obj (toSSet.obj (gradingGamma.{u}.nabla.E n))) x) := by
  refine ⟨fun a b => (gradingNablaRealHomeo_homotopy_bijective.{u} n k x).injective ?_⟩
  exact (natGamma_nabla_higher_homotopy_at n k hn hk
    (gradingNablaRealHomeo.{u} n x)).elim _ _

end StableAdams.ArithmeticFractureSquare.ClassicalAdams.SegalInterval
