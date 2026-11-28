module

public import StableAdams.AlgebraicTopology.EilenbergMacLane.Spectrum.LoopModule
public import StableAdams.AlgebraicTopology.SimplicialSet.KanComplex.HomotopyGroup.BasepointConjugacy
public import StableAdams.AlgebraicTopology.SimplicialModule.HomotopyGroup.MooreHomology
public import StableAdams.AlgebraicTopology.Spectra.Sequential.StableHomotopyGroup.Basic
import Mathlib.Tactic.Linter.HaveILetI
import StableAdams.Topology.Homotopy.HomotopyGroup.LoopMapWeakEquivalence
import StableAdams.AlgebraicTopology.Spectra.Sequential.OmegaSpectrum.StableIffLevelEquivalence
import StableAdams.AlgebraicTopology.Spectra.Sequential.OmegaSpectrum.Replacement.IsOmegaSpectrum
import StableAdams.AlgebraicTopology.EilenbergMacLane.Spectrum.LevelHomotopyGroup
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The actual suspension maps of `HM` are Moore-homology maps of the curried structure map

For the actual sequential transition `suspMap n (k + 1) : π_{k+1}(|HMₙ|) → π_{k+2}(|HMₙ₊₁|)` (loop coordinate
appended last), the factorizations `suspMap = loopShift ∘ π(αₙ)` (`RelativeCategoryHammocks.suspMap_eq`) and
`αₙ = e ∘ |curry σₙ|` (`OmegaSpectrumReplacement.realAdjoint_eq_kanLoopEval_comp`), the weak equivalence `e`
(`TwoSidedNerveBarComparison.isWeakHomotopyEquivalence_kanLoopEval`), the Milnor unit and singular–cubical conjugacies
(`Connectivity.conj_unit`, `conj_sing`) and the Moore naturality (`homotopyEquiv_naturality`) give:

**`bijective_suspMap_of_homology`**: if `H_{k+1}(N(curryMod M n))` is bijective, then `suspMap n (k + 1)` is
bijective. Only a statement about the normalized Moore complexes of `levelModule M n` and `loopModule M (n + 1)`
remains.
-/

noncomputable section

open CategoryTheory Limits Opposite Simplicial AlgebraicTopology

namespace StableAdams.ConnectiveComplexKTheory.HZ

open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.MonoidGamma StableAdams.ArithmeticFractureSquare.SimplicialModel StableAdams.ConnectiveComplexKTheory.Connectivity

variable (M : Type) [AddCommGroup M]

/-- The simplicial Moore conjugacy for the curried structure map. -/
theorem conj_mapπ_curryMod (n k : ℕ) :
    Conj (KanCx.mapπ (n := k + 1) (Umap (curryMod M n)) (zeroV_map (curryMod M n)))
      (HomologicalComplex.homologyMap ((normalizedMooreComplex _).map (curryMod M n)) (k + 1)).hom :=
  ⟨homotopyEquiv (levelModule M n) k, homotopyEquiv (loopModule M (n + 1)) k,
    fun s => (homotopyEquiv_naturality k (curryMod M n) s).symm⟩

/-- **Reduction of the actual transition to Moore homology.** -/
theorem bijective_suspMap_of_homology (n k : ℕ)
    (h : Function.Bijective
      (HomologicalComplex.homologyMap ((normalizedMooreComplex _).map (curryMod M n)) (k + 1)).hom) :
    Function.Bijective ((gammaSpace M).nabla.suspMap n (k + 1)) := by
  rw [RelativeCategoryHammocks.suspMap_eq]
  refine (PuncturedCellRetraction.LoopSpaceHomotopyGroupShift.loopShiftMulEquiv k _).bijective.comp ?_
  rw [RelativeCategoryHammocks.LoopWeak.bijective_hgMap_iff, OmegaSpectrumReplacement.realAdjoint_eq_kanLoopEval_comp, homotopyGroupMap_comp]
  haveI : SSet.KanComplex (PtSSet.toSSet.obj ((gammaSpace M).nabla.E (n + 1))) := kanComplex_level M (n + 1)
  haveI : SSet.KanComplex (PtSSet.toSSet.obj (PtSSet.loop ((gammaSpace M).nabla.E (n + 1)))) :=
    kanComplex_U (loopModule M (n + 1))
  haveI : SSet.KanComplex (PtSSet.toSSet.obj ((gammaSpace M).nabla.E n)) := kanComplex_level M n
  refine ((TwoSidedNerveBarComparison.isWeakHomotopyEquivalence_kanLoopEval ((gammaSpace M).nabla.E (n + 1))).2 k _).comp ?_
  let g := PtSSet.toSSet.map (PtSSet.curryEquiv ((gammaSpace M).nabla.σ n))
  let v : (PtSSet.toSSet.obj ((gammaSpace M).nabla.E n)) _⦋0⦌ := levelPt M n
  have h1 : Function.Bijective (KanCx.mapπ (n := k + 1) g (rfl : g.app _ v = _)) :=
    (conj_mapπ_of_eq g (k + 1) (zeroV_map (curryMod M n)) rfl).bijective_iff.1
      ((conj_mapπ_curryMod M n k).bijective_iff.2 h)
  have h2 := ((conj_unit g (k + 1) v).trans (conj_sing (SSet.toTop.map g) (k + 1) _)).bijective_iff.1 h1
  change Function.Bijective (homotopyGroupMap (Fin (k + 1)) (SSet.toTop.map g).hom
    (PtSSet.realBase ((gammaSpace M).nablaLevel n)))
  rw [realBase_eq_vertex]
  exact h2

end StableAdams.ConnectiveComplexKTheory.HZ
