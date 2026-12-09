module

public import StableAdams.AlgebraicTopology.GammaSpace.RigidSection.FiberHomology.ReplacedProjection
import StableAdams.AlgebraicTopology.GammaSpace.RigidSection.ReedyReplacement.UnitEquivalence
import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.Connectivity.SectionSimplyConnected
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Simplicial StableAdams.GammaSpaceHomotopyTheory StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections
open StableAdams.ArithmeticFractureSquare.RigidReedyU StableAdams.ArithmeticFractureSquare.RigidReedyU.Constr
open StableAdams.ArithmeticFractureSquare.ModP.Et StableAdams.ArithmeticFractureSquare.SerreSingularTransport StableAdams.ArithmeticFractureSquare.SimplicialModel

noncomputable section
universe u

namespace StableAdams.RankOneFiberDegree

abbrev anchoredFibreHomology (R : Type u) [CommRing R] (k : ℕ)
    (A : RigSObj.{u}) (n : ℕ) (J : Vec n) (S : RS n)
    (b : SSet.toTop.obj (((RF.obj A).X.sec n J).obj (zeroRS n))) :=
  NH R k (TopCat.toSSet.obj
    (fiberTop (realizedProjection (RF.obj A) n J S) b))

theorem section_replacement_simplyConnected_iff (A : RigSObj.{u}) (n : ℕ) (J : Vec n) (S : RS n) :
    SimplyConnectedSpace (SSet.toTop.obj ((A.X.sec n J).obj S)) ↔
      SimplyConnectedSpace (SSet.toTop.obj (((RF.obj A).X.sec n J).obj S)) :=
  section_simplyConnected_iff (.rel _ _ ⟨ηR.app A, isEquiv_ηR A⟩) n J S

end StableAdams.RankOneFiberDegree
