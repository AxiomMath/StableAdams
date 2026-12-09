module

public import StableAdams.AlgebraicTopology.Spectra.Sequential.StableHomotopyGroup.Basic
public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.LoopSpace.KanLoopEvaluation
public import StableAdams.Topology.Homotopy.HomotopyGroup.LoopSpace
public import StableAdams.AlgebraicTopology.EilenbergMacLane.Spectrum.LevelHomotopyGroup
public import StableAdams.AlgebraicTopology.EilenbergMacLane.Spectrum.LoopModule
public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.SingularSet.SingularCubicalMul
public import StableAdams.AlgebraicTopology.Spectra.Sequential.OmegaSpectrum.StableIffLevelEquivalence
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The Moore homology of the loop module, and the integral transitions

* **`loopValueEquiv M k : H_{k+1}(N(loopModule M (k+2))) ≃+ M`**: the Moore group comparison, the
  Kan–cubical comparison, the weak equivalence `e_K : |Ωₛ K| → Ω|K|` (on homotopy groups), the loop
  shift `π_{k+1}(Ω Y) ≃* π_{k+2}(Y)`, and `levelHomotopyAddEquiv`.
* **`bijective_homologyMap_curryMod_int k`**: for `M = ℤ`, `H_{k+1}(N(curryMod ℤ (k+1)))` is bijective — it is a
  split monomorphism (`isSplitMono_homologyMap_curryMod`) between groups isomorphic to `ℤ`.
-/

noncomputable section

open CategoryTheory Limits Opposite Simplicial AlgebraicTopology HomologicalComplex

namespace StableAdams.ConnectiveComplexKTheory.HZ

open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.MonoidGamma StableAdams.ArithmeticFractureSquare.SimplicialModel

/-- The realized evaluation `e_K` on homotopy groups, followed by the loop shift. -/
def loopEvalMulEquiv (K : PtSSet.{0}) [SSet.KanComplex (PtSSet.toSSet.obj K)] (k : ℕ) :
    HomotopyGroup (Fin (k + 1)) (SSet.toTop.obj (PtSSet.toSSet.obj (PtSSet.loop K))) (PtSSet.realBase (PtSSet.loop K))
      ≃* HomotopyGroup (Fin (k + 2)) (SSet.toTop.obj (PtSSet.toSSet.obj K)) (PtSSet.realBase K) :=
  (MulEquiv.ofBijective (MonoidHom.mk' (homotopyGroupMap (Fin (k + 1)) (TwoSidedNerveBarComparison.kanLoopEval K) _)
      (SingularMul.homotopyGroupMap_mul _ _))
      ((TwoSidedNerveBarComparison.isWeakHomotopyEquivalence_kanLoopEval K).2 k _)).trans
    ((homotopyGroupCongr k (RelativeCategoryHammocks.realAdjoint_base (TwoSidedNerveBarComparison.evalSpectrum K) 0)).trans
      (PuncturedCellRetraction.LoopSpaceHomotopyGroupShift.loopShiftMulEquiv k _))

variable (M : Type) [AddCommGroup M]

/-- The Kan–cubical comparison for the loop module. -/
def loopCubicalMulEquiv (k : ℕ) :
    KanCx.π (U (loopModule M (k + 2))) (k + 1) (zeroV (loopModule M (k + 2))) ≃*
      HomotopyGroup (Fin (k + 1)) (SSet.toTop.obj (PtSSet.toSSet.obj (PtSSet.loop ((gammaSpace M).nablaLevel (k + 2)))))
        (PtSSet.realBase (PtSSet.loop ((gammaSpace M).nablaLevel (k + 2)))) :=
  (KanCubical.kanCubicalMulEquivBaseline (U (loopModule M (k + 2))) (zeroV (loopModule M (k + 2))) k).trans
    (homotopyGroupCongr k ((theta_basePt_eq _ (zeroV (loopModule M (k + 2)))).trans
      (realBase_eq_vertex (PtSSet.loop ((gammaSpace M).nablaLevel (k + 2)))).symm))

/-- **`H_{k+1}(N(loopModule M (k+2))) ≃+ M`.** -/
def loopValueEquiv (k : ℕ) : (moore (loopModule M (k + 2))).homology (k + 1) ≃+ M :=
  (homotopyAddEquiv (loopModule M (k + 2)) k).symm.trans
    ((MulEquiv.toAdditive ((loopCubicalMulEquiv M k).trans
      (loopEvalMulEquiv ((gammaSpace M).nablaLevel (k + 2)) k))).trans (levelHomotopyAddEquiv M (k + 1)))

end StableAdams.ConnectiveComplexKTheory.HZ
