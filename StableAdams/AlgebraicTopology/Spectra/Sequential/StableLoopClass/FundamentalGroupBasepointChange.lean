module

public import StableAdams.AlgebraicTopology.Spectra.Sequential.LoopClass.Basic
public import StableAdams.AlgebraicTopology.Spectra.Sequential.StableLoopClass.FundamentalGroupEquiv
public import StableAdams.AlgebraicTopology.Spectra.Sequential.StableLoopClass.RoofMap
import Mathlib.CategoryTheory.Shift.Basic
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.Spectra.Sequential.StableLoopClass.BasepointChange
import StableAdams.Tactic.Extensions

@[expose] public section

open Topology StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.Spectrum StableAdams.MappingTorusLoopClass StableAdams.ArithmeticFractureSquare.Serre
open scoped Topology.Homotopy

namespace StableAdams.PLocalStableAdamsConjecture

private theorem fundamental_conjugate {X : Type*} [TopologicalSpace X] {x y : X}
    (path : Path x y) (loop : Path x x) :
    FundamentalGroup.fromPath ⟦path.symm.trans (loop.trans path)⟧ =
      FundamentalGroup.fundamentalGroupMulEquivOfPath path (FundamentalGroup.fromPath ⟦loop⟧) := by
  rfl

theorem piOne_basepointChange_fundamental {X : Type*} [TopologicalSpace X] {x y : X}
    (path : Path x y) (source : HomotopyGroup (Fin 1) X x) :
    HomotopyGroup.pi1MulEquivFundamentalGroup (basepointChange path 1 source) =
      FundamentalGroup.fundamentalGroupMulEquivOfPath path (HomotopyGroup.pi1MulEquivFundamentalGroup source) := by
  induction source using Quotient.inductionOn with
  | _ cube =>
    let loop := genLoopEquivOfUnique (Fin 1) cube
    have recover : (genLoopEquivOfUnique (Fin 1)).symm loop = cube := Equiv.symm_apply_apply _ _
    rw [← recover, basepointChange_one_conjugate]
    change FundamentalGroup.fromPath ⟦genLoopEquivOfUnique (Fin 1) ((genLoopEquivOfUnique (Fin 1)).symm _)⟧ = _
    rw [Equiv.apply_symm_apply]
    change _ = FundamentalGroup.fundamentalGroupMulEquivOfPath path
      (FundamentalGroup.fromPath ⟦genLoopEquivOfUnique (Fin 1) ((genLoopEquivOfUnique (Fin 1)).symm loop)⟧)
    rw [Equiv.apply_symm_apply]
    exact fundamental_conjugate path loop

theorem stableTrace_fundamental_transport_to_zero {E : Spectrum.{1}} (hE : E.IsOmegaSpectrum)
    {x : realizedZero E} (path : Path x (E.rb 0)) (loop : Path x x) :
    stableTrace E loop = stableFundamentalGroupAt hE (E.rb 0)
      (Additive.ofMul (FundamentalGroup.fundamentalGroupMulEquivOfPath path (FundamentalGroup.fromPath ⟦loop⟧))) := by
  rw [← fundamental_conjugate path loop]
  exact stableTrace_at_mark_to_strictZero hE path loop _ (basepointChange_one_conjugate path loop)

end StableAdams.PLocalStableAdamsConjecture
