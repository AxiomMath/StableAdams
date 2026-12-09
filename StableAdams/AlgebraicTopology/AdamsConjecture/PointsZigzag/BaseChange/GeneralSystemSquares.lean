module

public import StableAdams.AlgebraicTopology.AdamsConjecture.PointsZigzag.BaseChange.GeneralSystem

@[expose] public section

/-!
# The generic points bridge components and its piece and rigid-category squares
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite StableAdams.GammaSpaceHomotopyTheory StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.GradedPermCat
  StableAdams.AlgebraicPermutativeCategories.FullDomain StableAdams.AlgebraicPermutativeCategories.StrictPermCat StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.ArithmeticFractureSquare.TeichFrob
 StableAdams.AlgebraicPermutativeCategories.EtGamma

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.PointNerve

set_option maxHeartbeats 20000000

variable {P' : GradedPermCat (Over specC)} {P : GradedPermCat (Over ZB)} (β : BCHom πZ P' P)
  (hX : ∀ i s, IsPullback (β.φX i s).left ((P'.X i).obj s).hom ((P.X i).obj s).hom πZ)
  (hG : ∀ i, IsPullback (β.φG i).left (P'.G i).hom (P.G i).hom πZ)
  (hP' : GoodFactors P') (hpt' : P'.BasepointFixed) (hpt : P.BasepointFixed)
  (hcs' : ConstSymm P') (hcs : ConstSymm P)

/-- `CT` contains every full nerve. -/
lemma hDG : ∀ {n : ℕ} (J : Fin n → ℕ), CT (diagN P J) := fun _ => trivial

/-- `CT` contains every rigid nerve. -/
lemma hRG : ∀ {n : ℕ} (J : Fin n → ℕ) (S : Finset (Fin n)), CT (rigN P J S) := fun _ _ => trivial

end StableAdams.ArithmeticFractureSquare.PointNerve
