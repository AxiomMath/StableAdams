module

public import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.RankOneTorus.BarTorusLoop
public import StableAdams.AlgebraicTopology.GammaSpace.MappingTorus.Realization.SimplicialTorusProduct
import all StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.RankOneTorus.BarSimplicialTorus
import all StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.RankOneTorus.BarTorusLoop
public import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.RankOneTorus.BarSimplicialTorus

@[expose] public section

open CategoryTheory StableAdams.GammaSpaceHomotopyTheory
open StableAdams.ArithmeticFractureSquare.ClassicalAdams.ClosedMappingTorus

noncomputable section

namespace StableAdams.PLocalStableAdamsConjecture

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

open private fibreAdams from StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.RankOneTorus.BarSimplicialTorus
open private unaryAdams unaryReal unaryInterval unaryPrism unaryVertex baseLeg intervalLeg
  from StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.RankOneTorus.BarTorusLoop

variable (p q : ℕ) [Fact p.Prime] [Fact q.Prime] (hpq : p ≠ q)

/-- The actual strict corrected unary interval is the same simplicial
pushout as the coproduct-endpoint model. -/
def placCorrectedRankOneUnaryIntervalProductIso :
    simplicialEndPushout (fibreAdams p q hpq) ≅ placCorrectedRankOneUnaryInterval p q hpq :=
  simplicialEndPushoutProductIso (fibreAdams p q hpq)

/-- The ordinary corrected torus is homeomorphic to the realization of the
actual strict unary pushout used by the classifier. -/
def placCorrectedRankOneUnaryIntervalTorusHomeo :
    Torus (unaryAdams p q hpq) ≃ₜ SSet.toTop.obj (unaryInterval p q hpq) :=
  (realizedEndTorusHomeo (fibreAdams p q hpq)).trans
    (TopCat.homeoOfIso (SSet.toTop.mapIso (placCorrectedRankOneUnaryIntervalProductIso p q hpq)))

/-- The homeomorphism is the already specified map on the entire corrected torus. -/
theorem placCorrectedRankOneUnaryIntervalTorusHomeo_map (z : Torus (unaryAdams p q hpq)) :
    placCorrectedRankOneUnaryIntervalTorusHomeo p q hpq z =
      placCorrectedRankOneUnaryIntervalTorusMap p q hpq z := by
  let f := fibreAdams p q hpq
  let e := placCorrectedRankOneUnaryIntervalProductIso p q hpq
  induction z using Quot.ind with
  | mk z =>
    cases z with
    | inl x =>
      change SSet.toTop.map e.hom (realizedEndTorusHomeo f (vertex (realizedEnd f) x)) =
        unaryVertex p q hpq x
      rw [realizedEndTorusHomeo_vertex, ← ConcreteCategory.comp_apply, ← Functor.map_comp]
      exact congrArg (fun g => SSet.toTop.map g x) (simplicialEndPushoutProductIso_vertex f)
    | inr w =>
      change SSet.toTop.map e.hom (realizedEndTorusHomeo f (cylinder (realizedEnd f) w)) =
        unaryPrism p q hpq w
      rw [realizedEndTorusHomeo_cylinder, ← ConcreteCategory.comp_apply, ← Functor.map_comp]
      exact congrArg (fun g => SSet.toTop.map g (simplicialTorusPrismHomeo _ w))
        (simplicialEndPushoutProductIso_cylinder f)

end StableAdams.PLocalStableAdamsConjecture
