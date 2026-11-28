module

public import StableAdams.AlgebraicTopology.SingularHomology.SelfMapDegree.Descent
import StableAdams.Tactic.Extensions

@[expose] public section

open StableAdams.ArithmeticFractureSquare.Telescope

noncomputable section
namespace StableAdams.RankOneFiberDegree

variable {A : Type 1} {B : Type} [TopologicalSpace A] [TopologicalSpace B]
variable {a : A} {b : B} (E : BasedHomotopyEquiv A B a b)

def descendedFrameMap_forwardRel (l : C(A, A)) :
    (E.toFun.comp l).HomotopyRel ((descendedFrameMap E l).comp E.toFun) {a} :=
  (E.left.symm.compContinuousMap (E.toFun.comp l)).cast (by ext; rfl) (by ext; rfl)

end StableAdams.RankOneFiberDegree
