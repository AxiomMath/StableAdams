module

public import StableAdams.AlgebraicTopology.GammaSpace.RigidSection.ZeroSection.GradingFiber
import all StableAdams.AlgebraicTopology.AdamsConjecture.RankOne.LineSection.HomotopicRelOfTwoSkeletonEq
import all StableAdams.AlgebraicTopology.AdamsConjecture.AdamsOperation.UnderlyingSpace.ToZeroSpace
import all StableAdams.Topology.Homotopy.MappingTorus.Conjugation
public import StableAdams.AlgebraicTopology.AdamsConjecture.AdamsOperation.UnderlyingSpace.ToZeroSpace
public import StableAdams.Topology.Homotopy.MappingTorus.Conjugation
public import StableAdams.AlgebraicTopology.AdamsConjecture.RankOne.LineSection.HomotopicRelOfTwoSkeletonEq
import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.RankOneTorus.ZeroSectionAdams
import StableAdams.AlgebraicTopology.AdamsConjecture.RankOne.LineSection.SimplyConnected

@[expose] public section

open CategoryTheory StableAdams.AlgebraicPermutativeCategories StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.ConnectiveComplexKTheory.GammaBar
open StableAdams.ArithmeticFractureSquare StableAdams.ArithmeticFractureSquare.RigidReedyU.Constr
open StableAdams.ArithmeticFractureSquare.ClassicalAdams.ClosedMappingTorus
open StableAdams.ArithmeticFractureSquare.ClassicalAdams.SegalInterval
open StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneFractureMappingTorus

noncomputable section

namespace StableAdams.PLocalStableAdamsConjecture

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192

open private line from StableAdams.AlgebraicTopology.AdamsConjecture.RankOne.LineSection.HomotopicRelOfTwoSkeletonEq
open private markedFracture markedRFMap from StableAdams.AlgebraicTopology.AdamsConjecture.AdamsOperation.UnderlyingSpace.ToZeroSpace
open private conjugateTorus from StableAdams.Topology.Homotopy.MappingTorus.Conjugation

open StableAdams.ArithmeticFractureSquare.ClassicalAdams

variable (p q : ℕ) [Fact p.Prime] [Fact q.Prime]

private abbrev R := RF.obj (markedFracture p q)
private abbrev grade := RankOneFractureZero.rankOne
private abbrev sectionSpace := ((R p q).X.sec 1 grade).obj (zeroRS 1)
private abbrev fibre := RankOneFractureZero.X₁ p (wittComplexEmbedding q) (completedPointBaseVertex p) (pairingBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p)
private abbrev f := RankOneFractureZero.f₁ p (wittComplexEmbedding q) (completedPointBaseVertex p) (pairingBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p)
private abbrev a := placMarkedLocalizedLineEnd p q grade
private abbrev b := realizedEnd (f p q)

/-- The marked rank-one zero section is the actual original rank-one grading fibre. -/
def placMarkedLocalizedRankOneSectionIso : sectionSpace p q ≅ fibre p q :=
  zeroSectionFiberIso (R p q).X 1 grade

theorem placMarkedLocalizedRankOneSectionIso_adams :
    placMarkedUnaryZeroAdams p q grade ≫ (placMarkedLocalizedRankOneSectionIso p q).hom =
      (placMarkedLocalizedRankOneSectionIso p q).hom ≫ f p q :=
  (zeroSectionFiberIso_natural (R p q).X
    (show RigSHom (R p q).X (R p q).X from markedRFMap p q) 1 grade).symm

private def realizationHomeo : line p q grade ≃ₜ SSet.toTop.obj (fibre p q) :=
  TopCat.homeoOfIso (SSet.toTop.mapIso (placMarkedLocalizedRankOneSectionIso p q))

private theorem realized_square (x : line p q grade) :
    realizationHomeo p q (a p q x) = b p q (realizationHomeo p q x) := by
  have h := congrArg SSet.toTop.map (placMarkedLocalizedRankOneSectionIso_adams p q)
  simp only [Functor.map_comp] at h
  exact ConcreteCategory.congr_hom h x

/-- The strict Adams square gives a homeomorphism of the ordinary closed mapping tori. -/
def placMarkedLocalizedRankOneTorusHomeo : Torus (a p q) ≃ₜ Torus (b p q) :=
  conjugateTorus (a p q) (b p q) (realizationHomeo p q) (realized_square p q)

theorem placMarkedLocalizedRankOneTorusHomeo_vertex (x : line p q grade) :
    placMarkedLocalizedRankOneTorusHomeo p q (vertex (a p q) x) =
      vertex (b p q) (realizationHomeo p q x) := rfl

theorem placMarkedLocalizedRankOneFibre_simplyConnected (hpq : p ≠ q) :
    SimplyConnectedSpace (SSet.toTop.obj (fibre p q)) := by
  let := placMarkedRFUnary_simplyConnected p q hpq grade
  exact (realizationHomeo p q).symm.toHomotopyEquiv.simplyConnectedSpace

end StableAdams.PLocalStableAdamsConjecture
