module

public import StableAdams.AlgebraicTopology.AdamsConjecture.ComparisonZigzag.ThreeRows
public import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.PLocalization.Special
import StableAdams.AlgebraicTopology.GammaSpace.RigidSection.Special.GeneralLinear
import StableAdams.AlgebraicTopology.GammaSpace.RigidSection.Special.ULift
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The Segal condition for the literal topological GL row

The actual realized May-to-row equivalence transports the May Segal condition
onto the topological row, including its collapsed zero grade.
-/

open CategoryTheory StableAdams.GammaSpaceHomotopyTheory StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections
open StableAdams.ArithmeticFractureSquare.PointNerve StableAdams.ArithmeticFractureSquare.RigidReedyU.PLoc
open StableAdams.ArithmeticFractureSquare.Coherent StableAdams.RigidSectionFiberSegal StableAdams.ArithmeticFractureSquare.ModP.Et
open StableAdams.AlgebraicPermutativeCategories StableAdams.EtaleHomotopyType StableAdams.EtaleHomotopyType.RigidNerveEtaleComparison
noncomputable section
set_option autoImplicit false
namespace StableAdams.ArithmeticFractureSquare.ClassicalAdams.SegalInterval

/-- The literal uncompleted topological GL row satisfies all fibre Segal conditions. -/
theorem topGL_segalWeak (eT : Vtx (singularAnalyticRealization (𝟭 SSet.{0}))) :
    SegalWeak (glDiskRigidSections (singularAnalyticRealization (𝟭 SSet.{0})) eT) :=
  (segalWeak_iff_of_isEquiv (betaGL eT) (isEquiv_betaGL eT)).1
    (ulift_segalWeak glMay_segalWeak)

end StableAdams.ArithmeticFractureSquare.ClassicalAdams.SegalInterval
