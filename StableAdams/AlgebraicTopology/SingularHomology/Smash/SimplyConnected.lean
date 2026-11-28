module

public import StableAdams.AlgebraicTopology.SingularHomology.Smash.Wedge
import StableAdams.AlgebraicTopology.SingularHomology.Smash.RelativeHomology
import StableAdams.AlgebraicTopology.SingularHomology.Attachment.CollapseSimplyConnected
import StableAdams.Topology.Compactness.CompactlyGenerated.KificationSimplyConnected
import TauCeti.AlgebraicTopology.FundamentalGroup.Product
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Topology Set
open StableAdams.ArithmeticFractureSquare.NDR StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.OperadicCoendMonad.SmashCoh

noncomputable section

universe u

namespace StableAdams.ArithmeticFractureSquare.BinarySmashSimplyConnected

variable (A B : PSpace.{u})
  [UCompactlyGeneratedSpace.{u} A.X] [UCompactlyGeneratedSpace.{u} B.X]
  [PathConnectedSpace A.X] [PathConnectedSpace B.X]

theorem path_to_base (p : BinaryCoordinateWedge.Wedge A B) :
    Nonempty (Path p (BinaryCoordinateWedge.base A B)) := by
  rcases p.2 with hp | hp
  · have e : BinaryCoordinateWedge.axisB A B p.1.2 = p :=
      Subtype.ext (Prod.ext hp.symm rfl)
    rw [← e]
    exact ⟨(PathConnectedSpace.somePath p.1.2 B.pt).map (BinaryCoordinateWedge.axisB A B).continuous⟩
  · have e : BinaryCoordinateWedge.axisA A B p.1.1 = p :=
      Subtype.ext (Prod.ext rfl hp.symm)
    rw [← e]
    exact ⟨(PathConnectedSpace.somePath p.1.1 A.pt).map (BinaryCoordinateWedge.axisA A B).continuous⟩

theorem wedge_pathConnected : PathConnectedSpace (BinaryCoordinateWedge.Wedge A B) where
  nonempty := ⟨BinaryCoordinateWedge.base A B⟩
  joined p q := by
    obtain ⟨α⟩ := path_to_base A B p
    obtain ⟨β⟩ := path_to_base A B q
    exact ⟨α.trans β.symm⟩

theorem smash_simplyConnected [SimplyConnectedSpace A.X] [SimplyConnectedSpace B.X]
    (hA : IsClosedHEP.{u} ({A.pt} : Set A.X)) (hB : IsClosedHEP.{u} ({B.pt} : Set B.X)) :
    SimplyConnectedSpace (TopSmash A.pt B.pt) := by
  have : SimplyConnectedSpace (BinarySmashRelativeHomology.Product A B) :=
    KifiedSimplyConnected.simplyConnected (X := A.X × B.X)
  have : PathConnectedSpace (BinarySmashRelativeHomology.Wedge A B) := wedge_pathConnected A B
  exact ClosedHEPCollapseSimplyConnected.collapse_simplyConnected
    (BinarySmashRelativeHomology.wedge_closedHEP A B hA hB)
    (BinarySmashRelativeHomology.quotientMap A B)
    (BinarySmashRelativeHomology.wedgePoint A B) isQuotientMap_quot_mk topSmash_mk_eq_iff

end StableAdams.ArithmeticFractureSquare.BinarySmashSimplyConnected
