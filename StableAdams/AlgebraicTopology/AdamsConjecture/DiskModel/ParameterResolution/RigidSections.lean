module

public import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.ParameterResolution.Symmetry
public import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.ParameterResolution.PermutationRepresentation
public import StableAdams.AlgebraicTopology.GammaSpace.May.Graded.Functoriality
public import StableAdams.AlgebraicTopology.AdamsConjecture.GradedPermutative.ComplexPoints.MayCoordinates.Hypotheses

@[expose] public section

/-!
# A constant symmetry is its value at the basepoints

`constSym_eq_sig`: for a graded topological permutative category `P` with constant symmetry, the
chosen constant symmetry label in grades `i`, `j` is `P.sig i j` at the basepoints.
-/

open Topology StableAdams.SectionedFibrationClassification StableAdams.AlgebraicPermutativeCategories StableAdams.ConnectiveComplexKTheory StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.ConnectiveComplexKTheory.ForwardMay
  StableAdams.ConnectiveComplexKTheory.Graded

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.Coherent

variable (D : GradedTopData) (A : ParAct D) (hS : ParSig A)

/-- A constant symmetry is determined by its value at the basepoints. -/
theorem constSym_eq_sig {P : GradedTPC.{0}} (hC : P.ConstantSymmetry) (i j : ℕ) :
    ((Classical.choose hC i j : (P.G (i + j))ˣ) : P.G (i + j)) = P.sig i j (P.pt i) (P.pt j) :=
  (Classical.choose_spec hC i j (P.pt i) (P.pt j)).symm

end StableAdams.ArithmeticFractureSquare.Coherent
