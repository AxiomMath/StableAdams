module

public import StableAdams.Topology.Category.CGWH.Smash.Iterated.Flattening
public import StableAdams.AlgebraicTopology.SingularHomology.Attachment.ClosedHEPDoubleCylinder
import StableAdams.AlgebraicTopology.SingularHomology.Attachment.CollapseHomology
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Limits Topology Set
open StableAdams.ArithmeticFractureSquare.NDR StableAdams.ArithmeticFractureSquare.CWCat StableAdams.ArithmeticFractureSquare.ClosedHEPAttachment
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.OperadicCoendMonad.SmashCoh

noncomputable section

universe u

namespace StableAdams.ArithmeticFractureSquare.BinaryCoordinateWedge

abbrev Index : Type u := ULift.{u} Bool

def family (A B : PSpace.{u}) (i : Index.{u}) : PSpace.{u} := if i.down then A else B

def inclusion (A B : PSpace.{u}) (i : Index.{u}) :
    TopCat.of ({(family A B i).pt} : Set (family A B i).X) ⟶ TopCat.of (family A B i).X :=
  TopCat.ofHom (incl _)

def pointMaps (A B : PSpace.{u}) (i : Index.{u}) :
    C(({(family A B i).pt} : Set (family A B i).X), PUnit.{u+1}) := ContinuousMap.const _ .unit

variable (A B : PSpace.{u})
  (hA : IsClosedHEP.{u} ({A.pt} : Set A.X)) (hB : IsClosedHEP.{u} ({B.pt} : Set B.X))

include hA hB in
theorem pairs (i : Index.{u}) : ClosedPair (inclusion A B i) := by
  rcases i with ⟨i⟩
  cases i
  · exact ClosedHEPCollapseHomology.closedPair hB
  · exact ClosedHEPCollapseHomology.closedPair hA

abbrev Attachment := CatAttach (isEmbedding_of_closedPair (pairs A B hA hB)) (pointMaps A B)

def cellA : C(A.X, Attachment A B hA hB) :=
  catInCell (isEmbedding_of_closedPair (pairs A B hA hB)) (pointMaps A B) ⟨true⟩

def cellB : C(B.X, Attachment A B hA hB) :=
  catInCell (isEmbedding_of_closedPair (pairs A B hA hB)) (pointMaps A B) ⟨false⟩

def attachBase : Attachment A B hA hB :=
  catInBase (isEmbedding_of_closedPair (pairs A B hA hB)) (pointMaps A B) .unit

theorem cellA_base : cellA A B hA hB A.pt = attachBase A B hA hB :=
  catInCell_j (isEmbedding_of_closedPair (pairs A B hA hB)) (pointMaps A B) ⟨true⟩ ⟨A.pt, rfl⟩

theorem cellB_base : cellB A B hA hB B.pt = attachBase A B hA hB :=
  catInCell_j (isEmbedding_of_closedPair (pairs A B hA hB)) (pointMaps A B) ⟨false⟩ ⟨B.pt, rfl⟩

abbrev Wedge := {p : KSpace (A.X × B.X) // p.1 = A.pt ∨ p.2 = B.pt}

def base : Wedge A B := ⟨(A.pt, B.pt), Or.inl rfl⟩

def projA : C(Wedge A B, A.X) :=
  ⟨fun p ↦ p.1.1, continuous_fst.comp ((continuous_ofKSpace _).comp continuous_subtype_val)⟩

def projB : C(Wedge A B, B.X) :=
  ⟨fun p ↦ p.1.2, continuous_snd.comp ((continuous_ofKSpace _).comp continuous_subtype_val)⟩

variable [UCompactlyGeneratedSpace.{u} A.X] [UCompactlyGeneratedSpace.{u} B.X]

def axisA : C(A.X, Wedge A B) :=
  ⟨fun x ↦ ⟨(x, B.pt), Or.inr rfl⟩,
    (continuous_toKSpace (fun x : A.X ↦ (x, B.pt)) (by fun_prop)).subtype_mk _⟩

def axisB : C(B.X, Wedge A B) :=
  ⟨fun y ↦ ⟨(A.pt, y), Or.inl rfl⟩,
    (continuous_toKSpace (fun y : B.X ↦ (A.pt, y)) (by fun_prop)).subtype_mk _⟩

def axis (i : Index.{u}) : C((family A B i).X, Wedge A B) := by
  rcases i with ⟨i⟩
  cases i
  · exact axisB A B
  · exact axisA A B

theorem axis_base (i : Index.{u}) : axis A B i (family A B i).pt = base A B := by
  rcases i with ⟨i⟩
  cases i <;> rfl

def toWedge : C(Attachment A B hA hB, Wedge A B) :=
  catAttachDesc (isEmbedding_of_closedPair (pairs A B hA hB)) (pointMaps A B)
    (ContinuousMap.const _ (base A B)) (axis A B) fun i z ↦ by
      obtain ⟨z, rfl⟩ := z
      exact axis_base A B i

def fromWedgeFun (p : Wedge A B) : Attachment A B hA hB := by
  classical
  exact if p.1.1 = A.pt then cellB A B hA hB p.1.2 else cellA A B hA hB p.1.1

theorem fromWedgeFun_axisA (x : A.X) :
    fromWedgeFun A B hA hB (axisA A B x) = cellA A B hA hB x := by
  classical
  change (if x = A.pt then cellB A B hA hB B.pt else cellA A B hA hB x) = _
  split_ifs with h
  · subst h
    exact (cellB_base A B hA hB).trans (cellA_base A B hA hB).symm
  · rfl

theorem fromWedgeFun_axisB (y : B.X) :
    fromWedgeFun A B hA hB (axisB A B y) = cellB A B hA hB y := by
  simp [fromWedgeFun, axisB]

variable [T2Space A.X] [T2Space B.X]

theorem continuous_fromWedgeFun : Continuous (fromWedgeFun A B hA hB) := by
  let L : Set (Wedge A B) := {p | p.1.2 = B.pt}
  let R : Set (Wedge A B) := {p | p.1.1 = A.pt}
  have hl : IsClosed L := isClosed_eq (projB A B).continuous continuous_const
  have hr : IsClosed R := isClosed_eq (projA A B).continuous continuous_const
  have hcL : ContinuousOn (fromWedgeFun A B hA hB) L := by
    apply ((cellA A B hA hB).continuous.comp (projA A B).continuous).continuousOn.congr
    intro p hp
    have e : axisA A B p.1.1 = p := Subtype.ext (Prod.ext rfl hp.symm)
    rw [← e]
    exact fromWedgeFun_axisA A B hA hB p.1.1
  have hcR : ContinuousOn (fromWedgeFun A B hA hB) R := by
    apply ((cellB A B hA hB).continuous.comp (projB A B).continuous).continuousOn.congr
    intro p hp
    have e : axisB A B p.1.2 = p := Subtype.ext (Prod.ext hp.symm rfl)
    rw [← e]
    exact fromWedgeFun_axisB A B hA hB p.1.2
  have e : L ∪ R = univ := by
    ext p
    exact ⟨fun _ ↦ trivial, fun _ ↦ p.2.symm⟩
  have h := hcL.union_of_isClosed hcR hl hr
  rw [e] at h
  exact continuousOn_univ.mp h

def fromWedge : C(Wedge A B, Attachment A B hA hB) :=
  ⟨fromWedgeFun A B hA hB, continuous_fromWedgeFun A B hA hB⟩

def homeo : Attachment A B hA hB ≃ₜ Wedge A B where
  toFun := toWedge A B hA hB
  invFun := fromWedge A B hA hB
  left_inv x := by
    induction x using catAttach_induction with
    | hB i b =>
      rcases i with ⟨i⟩
      cases i
      · exact fromWedgeFun_axisB A B hA hB b
      · exact fromWedgeFun_axisA A B hA hB b
    | hX x =>
      cases x
      exact (fromWedgeFun_axisB A B hA hB B.pt).trans (cellB_base A B hA hB)
  right_inv p := by
    rcases p.2 with hp | hp
    · have e : axisB A B p.1.2 = p := Subtype.ext (Prod.ext hp.symm rfl)
      rw [← e]
      change toWedge A B hA hB (fromWedgeFun A B hA hB (axisB A B p.1.2)) = _
      rw [fromWedgeFun_axisB]
      rfl
    · have e : axisA A B p.1.1 = p := Subtype.ext (Prod.ext rfl hp.symm)
      rw [← e]
      change toWedge A B hA hB (fromWedgeFun A B hA hB (axisA A B p.1.1)) = _
      rw [fromWedgeFun_axisA]
      rfl
  continuous_toFun := (toWedge A B hA hB).continuous
  continuous_invFun := (fromWedge A B hA hB).continuous

end StableAdams.ArithmeticFractureSquare.BinaryCoordinateWedge
