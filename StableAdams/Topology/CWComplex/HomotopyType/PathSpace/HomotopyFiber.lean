module

public import StableAdams.Topology.CWComplex.HomotopyType.WellPointed
import StableAdams.Topology.CWComplex.HomotopyType.Pointed
import StableAdams.Topology.CWComplex.HomotopyType.WhiskerVertexModel
import StableAdams.Topology.CWComplex.HomotopyType.PathSpace.MappingCylinderTriad
import StableAdams.Topology.Homotopy.MappingPathSpace.WellPointed
import StableAdams.Topology.CWComplex.HomotopyType.PathSpace.MetricRealizationTriad
import StableAdams.Topology.Homotopy.Cofibration.WellPointedHomotopyEquiv
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The actual endpoint fiber has CW type

For `f : X → Y` with `X`, `Y` of Hausdorff CW type and `y₀` a well-pointed point of `Y`:

1. choose a CW model `C ≃ₕ X` and a based CW model `(B, b) ≃ₕ (Y, y₀)` whose basepoint is a
   vertex (`PointedCWHomotopyType.hasPointedCWType_zeroCell_of_hasCWType`);
2. transport `f` to `f₁ = e_Y f e_X⁻¹ : C → B`; the path-fiber coherence interface
   (`PathModels.fiberEquivalence`) gives `P(f; y₀) ≃ₕ P(f₁; b)`, tracking the comparison homotopy
   `e_Y f ≃ f₁ e_X`;
3. cellular approximation (`Telescope.exists_cellular_homotopic`) gives a cellular `g ≃ f₁`, and
   the track change (`PathModels.trackChangeHomotopyEquiv`) gives `P(g; b) ≃ₕ P(f₁; b)`;
4. `hasCWType_pathFiber_cellular` (the cellular mapping cylinder as a CW triad and
   `cw_finite_path_triad_type`) gives the CW type of `P(g; b)`.

No well-pointedness of `X`, no basedness of `f` and no connectedness is used for the CW type;
the pointed version uses the point NDR theorem and the well-pointed bridge.
-/

open Set Topology unitInterval
open StableAdams.ArithmeticFractureSquare.PathModels StableAdams.ArithmeticFractureSquare.CWHEP StableAdams.ArithmeticFractureSquare.Telescope StableAdams.ArithmeticFractureSquare.NDR

noncomputable section

universe u

namespace StableAdams.ArithmeticFractureSquare.MappingPathCW

variable {X : Type u} {Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

/-- **The ordinary endpoint fiber has Hausdorff CW type.** -/
theorem hasCWType_pathFiber (f : C(X, Y)) {y₀ : Y} (hY : IsClosedHEP.{u} ({y₀} : Set Y))
    (hXc : HasCWType X) (hYc : HasCWType Y) : HasCWType (pathFiber f y₀) := by
  obtain ⟨Z, _, _, C, _, ⟨eX⟩⟩ := hXc
  let _ : Topology.CWComplex (univ : Set C) := Whisker.subtypeCW C
  obtain ⟨B, _, _, SB, b, jb, hjb, ⟨eY⟩⟩ := PointedCWHomotopyType.hasPointedCWType_zeroCell_of_hasCWType hY hYc
  let f₁ : C(C, B) := eY.toFun.comp (f.comp eX.invFun)
  obtain ⟨g, hg, hgh⟩ := exists_cellular_homotopic f₁
  let Da : HtpyEquivData X C := ⟨eX.toFun, eX.invFun, eX.left_inv.some, eX.right_inv.some⟩
  let Db : BasedHtpyEquivData Y B y₀ b :=
    CWHEP.BasedHomotopyEquiv.toBasedHtpyEquivData eY
  let H : (Db.e.comp f).Homotopy (f₁.comp Da.e) :=
    (((ContinuousMap.Homotopy.refl (eY.toFun.comp f)).comp eX.left_inv.some).symm).cast
      (by ext; rfl) (by ext; rfl)
  let E₁ := fiberEquivalence f₁ f Da Db H
  let E₂ := trackChangeHomotopyEquiv hgh.some b
  exact MetricTriadPathCW.hasCWType_of_homotopyEquiv (E₁.trans E₂.symm)
    (hasCWType_pathFiber_cellular g hg jb hjb)

/-- **The actual endpoint fiber has pointed Hausdorff CW type** at `(x₀, const_{y₀})`. -/
theorem hasPointedCWType_pathFiber {f : C(X, Y)} {x₀ : X} {y₀ : Y} (hf : f x₀ = y₀)
    (hX : IsClosedHEP.{u} ({x₀} : Set X)) (hY : IsClosedHEP.{u} ({y₀} : Set Y))
    (hXc : HasCWType X) (hYc : HasCWType Y) :
    HasPointedCWType (pathFiber f y₀) (pathFiberBase f hf) :=
  PointedCWHomotopyType.hasPointedCWType_of_hasCWType (isClosedHEP_pathFiber_base hf hX hY)
    (hasCWType_pathFiber f hY hXc hYc)

end StableAdams.ArithmeticFractureSquare.MappingPathCW
