module

public import StableAdams.AlgebraicTopology.GammaSpace.RigidSection.ReedyReplacement.Functor
public import StableAdams.AlgebraicTopology.SphericalFibration.SectionedFibration.SmashFiber.RealizedFactors
public import StableAdams.Tactic.Extensions

@[expose] public section

open Simplicial CategoryTheory Set Topology StableAdams.SectionedFibrationClassification StableAdams.ArithmeticFractureSquare.CompactTest
open StableAdams.ConnectiveComplexKTheory.Principalization StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections
open StableAdams.SectionedSmashFibration
open StableAdams.ArithmeticFractureSquare.RigidReedyU StableAdams.ArithmeticFractureSquare.RigidReedyU.Constr
open scoped unitInterval

noncomputable section
universe u

namespace StableAdams.RankOneFiberDegree

abbrev replacementDiagram (A : RigSObj.{u}) (J : Vec 1) : Rig 1 ⥤ SSet.{u} :=
  (RF.obj A).X.sec 1 J

abbrev rankOneFactors (X : SmashPow.PtSSet.{u}) (J : Vec 1) : CWFactors.{u} 1 :=
  realizedFactors X (fun i : Fin 1 ↦ J.val i.succ)

end StableAdams.RankOneFiberDegree
