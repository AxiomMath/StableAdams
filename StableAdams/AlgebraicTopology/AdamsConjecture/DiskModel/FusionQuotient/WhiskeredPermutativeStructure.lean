module

public import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.FusionQuotient.WhiskeredGradedFamily
public import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.FusionQuotient.HausdorffTensorSymmetry
import StableAdams.AlgebraicTopology.AdamsConjecture.GradedPermutative.ComplexPoints.MayCoordinates.Hypotheses
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The symmetry labels of the face-fusion object

* `dsig_const`: the realized `(𝒟, GL)` symmetry labels are constant (`realizedDGL_constSym`);
* `sigZ`, `phiZ_sigZ`: the symmetry label of `Z` is the realized label at the basepoints, acting as the block-swap
  permutation matrix (`glPt_sigR`, `sigT_eq_monoGL`);
* `sigZ_unit_left`, `sigZ_unit_right`: the label is trivial when one grade is `0` (the unit laws of
  `dDGL`).
-/

open unitInterval Matrix StableAdams.AlgebraicPermutativeCategories MulOpposite StableAdams.SectionedFibrationClassification Topology Set GradedPermCat
open StableAdams.ArithmeticFractureSquare.CompactTest StableAdams.ConnectiveComplexKTheory.SphereZigzagCoordinates

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.Coherent

open StableAdams.ArithmeticFractureSquare.DiskSphere StableAdams.ConnectiveComplexKTheory

/-- **The realized symmetry labels are constant.** -/
theorem dsig_const (i j : ℕ) (x : dDGL.X i) (y : dDGL.X j) :
    dDGL.sig i j x y = dDGL.sig i j (dDGL.pt i) (dDGL.pt j) := by
  obtain ⟨s, hs⟩ := realizedDGL_constSym
  exact (hs i j x y).trans (hs i j _ _).symm

/-- The symmetry label of the face-fusion object. -/
def sigZ (i j : ℕ) (_ : XZ i) (_ : XZ j) : dDGL.G (i + j) := dDGL.sig i j (dDGL.pt i) (dDGL.pt j)

theorem phiZ_sigZ (M M' : ℕ) (x : XZ (M + 1)) (y : XZ (M' + 1)) :
    phiZ (M + 1 + M') (sigZ (M + 1) (M' + 1) x y) = sigT M M' := by
  rw [sigT_eq_monoGL]
  exact glPt_sigR M M' _ _

theorem sigZ_unit_left (j : ℕ) (u : XZ 0) (y : XZ j) : sigZ 0 j u y = 1 := dDGL.sig_unit_left j _ _

theorem sigZ_unit_right (i : ℕ) (x : XZ i) (u : XZ 0) : sigZ i 0 x u = 1 := dDGL.sig_unit_right i _ _

end StableAdams.ArithmeticFractureSquare.Coherent
