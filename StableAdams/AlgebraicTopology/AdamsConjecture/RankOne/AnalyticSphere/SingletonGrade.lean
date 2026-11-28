module

public import StableAdams.AlgebraicTopology.AdamsConjecture.RankOne.AnalyticSphere.SectionInsertion
public import StableAdams.AlgebraicTopology.SphericalFibration.SectionedFibration.Basic
import StableAdams.Tactic.Extensions

@[expose] public section

open StableAdams.GammaSpaceHomotopyTheory StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections
open StableAdams.SectionedSmashFibration.SectionedGammaSpace

namespace StableAdams.RankOneFiberDegree

/-- The grade of the actual singleton projection is the selected positive unary grade. -/
theorem singletonGrade_eq_positiveAnalyticUnaryGrade {n : ℕ} (J : Vec n)
    (i : Fin n) {m : ℕ} (h : J.val i.succ = m + 1) :
    singletonGrade n J i = positiveAnalyticUnaryGrade m := by
  apply MonoidGamma.vec_one_ext ℕ
  rw [singletonGrade_one, h]
  rfl

end StableAdams.RankOneFiberDegree
