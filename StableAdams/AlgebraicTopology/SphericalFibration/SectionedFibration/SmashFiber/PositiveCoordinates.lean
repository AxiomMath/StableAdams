module

public import StableAdams.AlgebraicTopology.SphericalFibration.SectionedFibration.SmashFiber.CollapseIndices
public import StableAdams.AlgebraicTopology.SphericalFibration.SectionedFibration.SmashFiber.FlatCollapse
public import StableAdams.AlgebraicTopology.GammaSpace.RigidSection.CollapseQuotient.Fiber.CollapseHomeomorph
public import StableAdams.AlgebraicTopology.SphericalFibration.SectionedFibration.SmashFiber.QuotientComparison
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.Product.FiniteLimits
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Set Topology StableAdams.SectionedFibrationClassification
open StableAdams.ConnectiveComplexKTheory.Principalization StableAdams.GammaSpaceHomotopyTheory.OperadicCoendMonad.SmashCoh
open StableAdams.ArithmeticFractureSquare.NDR StableAdams.SimplicialSpaceRealization StableAdams.ArithmeticFractureSquare.StrictFibreGluing
set_option backward.isDefEq.respectTransparency false
noncomputable section
universe u

namespace StableAdams.SectionedSmashFibration

variable {n : ℕ} (U : Rig n) (J : Finset (Fin (n + 1))) (Yf : CWFactors.{u} n)

abbrev PosCrd := {j : Crd U // j.val.succ ∈ J}

def positiveFamily (j : PosCrd U J) : PSpace.{u} := ⟨Yf.Y j.val.val, Yf.y₀ j.val.val⟩

variable (hY : ∀ j : Crd U, j.val.succ ∉ J → Subsingleton (Yf.Y j.val))

def positiveCoordinates :
    Fobj Yf U ≃ₜ StableAdams.GammaSpaceHomotopyTheory.KSpace (∀ j : PosCrd U J, Yf.Y j.val.val) where
  toFun x j := coord Yf x j.val
  invFun y j := if h : j.val.succ ∈ J then y ⟨j, h⟩ else Yf.y₀ j.val
  left_inv x := by
    funext j
    dsimp
    split_ifs with hj
    · rfl
    · exact @Subsingleton.elim (Yf.Y j.val) (hY j hj) _ _
  right_inv y := by
    funext j
    change (if h : j.val.val.succ ∈ J then y ⟨j.val, h⟩ else Yf.y₀ j.val.val) = y j
    rw [dite_eq_left j.property]
  continuous_toFun := StableAdams.GammaSpaceHomotopyTheory.continuous_toKSpace _ (continuous_pi fun j => continuous_coord Yf j.val)
  continuous_invFun := continuous_toF Yf _ fun j => by
    unfold StableAdams.ConnectiveComplexKTheory.Principalization.coord
    change Continuous (fun y : StableAdams.GammaSpaceHomotopyTheory.KSpace (∀ j : PosCrd U J, Yf.Y j.val.val) =>
      if h : j.val.succ ∈ J then y ⟨j, h⟩ else Yf.y₀ j.val)
    split_ifs
    · exact (continuous_apply _).comp (StableAdams.GammaSpaceHomotopyTheory.continuous_ofKSpace _)
    · exact continuous_const

theorem positiveCoordinates_apply (x : Fobj Yf U) (j : PosCrd U J) :
    positiveCoordinates U J Yf hY x j = coord Yf x j.val := rfl

theorem positiveCoordinates_point :
    positiveCoordinates U J Yf hY (ptF Yf U) = fun j : PosCrd U J => Yf.y₀ j.val.val := rfl

variable [Nonempty (PosCrd U J)] (hJ : J ⊆ U.carrier) (h0 : (0 : Fin (n + 1)) ∉ J)

include hJ h0 in
omit [Nonempty (PosCrd U J)] in
theorem positiveCoordinates_carrier (x : Fobj Yf U) :
    x ∈ (positiveIndices U J).sup (piece (Ffun Yf) U) ↔
      Fat (positiveFamily U J Yf) (positiveCoordinates U J Yf hY x) := by
  rw [positive_union_carrier U J Yf hJ h0]
  constructor
  · rintro ⟨j, hj, hx⟩
    exact ⟨⟨j, hj⟩, hx⟩
  · rintro ⟨j, hx⟩
    exact ⟨j.val, j.property, hx⟩

def positiveCoordinateQuotientHomeo :
    coordinateQuotient Yf U (positiveIndices U J) ≃ₜ Flat (positiveFamily U J Yf) :=
  (StableAdams.ArithmeticFractureSquare.CanonicalFibreSource.collapseHomeo (positiveCoordinates U J Yf hY)
    _ _ (positiveCoordinates_carrier U J Yf hY hJ h0)).trans
      (flatCollapseHomeo (positiveFamily U J Yf))

theorem positiveCoordinateQuotientHomeo_left (x : Fobj Yf U) :
    positiveCoordinateQuotientHomeo U J Yf hY hJ h0 (Pushout.inB _ x) =
      Flat.mk (fun j : PosCrd U J => coord Yf x j.val) := rfl

theorem positiveCoordinateQuotientHomeo_point (x : PUnit.{u + 1}) :
    positiveCoordinateQuotientHomeo U J Yf hY hJ h0 (Pushout.inX _ x) =
      Flat.base (positiveFamily U J Yf) := rfl

end StableAdams.SectionedSmashFibration
