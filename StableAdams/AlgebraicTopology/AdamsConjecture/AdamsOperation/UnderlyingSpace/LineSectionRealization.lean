module

import all StableAdams.AlgebraicTopology.AdamsConjecture.AdamsOperation.UnderlyingSpace.ZeroSection
import all StableAdams.AlgebraicTopology.AdamsConjecture.AdamsOperation.UnderlyingSpace.LineSection

@[expose] public section

open CategoryTheory StableAdams.GammaSpaceHomotopyTheory StableAdams.AlgebraicPermutativeCategories StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.ConnectiveComplexKTheory.GammaBar
open StableAdams.ArithmeticFractureSquare.PointNerve StableAdams.ArithmeticFractureSquare StableAdams.ArithmeticFractureSquare.HigherEM StableAdams.ArithmeticFractureSquare.RigidReedyU.Constr
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace StableAdams.PLocalStableAdamsConjecture
open private M from StableAdams.AlgebraicTopology.AdamsConjecture.AdamsOperation.UnderlyingSpace.ZeroSection
open private markedLine from StableAdams.AlgebraicTopology.AdamsConjecture.AdamsOperation.UnderlyingSpace.LineSection

private abbrev Q := SSetW.weakEquivalences.{1}.Q
private abbrev singQ := TopCat.toSSet ⋙ Q
private def unitIso (K : SSet.{1}) : Q.obj K ≅ singQ.obj (SSet.toTop.obj K) := by
  let _ : IsIso (Q.map (sSetTopAdj.unit.app K)) :=
    Localization.inverts Q SSetW.weakEquivalences _ (KanQuillen.isWeakEquivalence_unit K)
  exact asIso (Q.map (sSetTopAdj.unit.app K))

end StableAdams.PLocalStableAdamsConjecture
