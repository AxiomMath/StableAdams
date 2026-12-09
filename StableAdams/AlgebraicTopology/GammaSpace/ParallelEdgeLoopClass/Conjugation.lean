module

public import StableAdams.AlgebraicTopology.Spectra.Sequential.LoopClass.Basic
public import StableAdams.AlgebraicTopology.Spectra.Sequential.StableLoopClass.RoofMap
import Mathlib.CategoryTheory.Shift.Basic
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.Spectra.Sequential.LoopClass.Naturality
import StableAdams.AlgebraicTopology.Spectra.Sequential.StableLoopClass.FundamentalGroupBasepointChange
import StableAdams.AlgebraicTopology.Spectra.Sequential.StableLoopClass.BasepointChange
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.PtSSet StableAdams.GammaSpaceHomotopyTheory.Spectrum
open StableAdams.MappingTorusLoopClass StableAdams.ArithmeticFractureSquare.Serre Topology
open scoped Topology.Homotopy unitInterval

noncomputable section

namespace StableAdams.PLocalStableAdamsConjecture.GammaBinary

private def cubeLoop {X : Type*} [TopologicalSpace X] {x : X}
    (p : Path x x) : HomotopyGroup (Fin 1) X x :=
  ⟦(genLoopEquivOfUnique (Fin 1)).symm p⟧

private theorem cube_path_read {X : Type*} [TopologicalSpace X] {x : X}
    (p : Path x x) :
    HomotopyGroup.pi1MulEquivFundamentalGroup (cubeLoop p) =
      FundamentalGroup.fromPath ⟦p⟧ := by
  change FundamentalGroup.fromPath ⟦genLoopEquivOfUnique (Fin 1)
    ((genLoopEquivOfUnique (Fin 1)).symm p)⟧ = _
  rw [Equiv.apply_symm_apply]

theorem stableTrace_conjugateClass (E : Spectrum.{1})
    {x y : realizedZero E} (e : Path x y) (p : Path x x) (q : Path y y)
    (h : FundamentalGroup.fundamentalGroupMulEquivOfPath e
        (FundamentalGroup.fromPath ⟦p⟧) = FundamentalGroup.fromPath ⟦q⟧) :
    stableTrace E p = stableTrace E q := by
  apply stableTrace_basepointChange E e p q
  apply HomotopyGroup.pi1MulEquivFundamentalGroup.injective
  change HomotopyGroup.pi1MulEquivFundamentalGroup (basepointChange e 1 (cubeLoop p)) =
    HomotopyGroup.pi1MulEquivFundamentalGroup (cubeLoop q)
  exact (piOne_basepointChange_fundamental e (cubeLoop p)).trans
    ((congrArg (FundamentalGroup.fundamentalGroupMulEquivOfPath e) (cube_path_read p)).trans
      (h.trans (cube_path_read q).symm))

theorem stableTrace_refl_any (E : Spectrum.{1}) (x : realizedZero E) :
    stableTrace E (Path.refl x) = 0 := by
  let a := iterPoint E x 2
  have hiter : iterLoop E (Path.refl x) 2 = Path.refl a :=
    Path.ext (funext fun t ↦ iterLoop_apply E (Path.refl x) 2 t)
  have hclass : iterLoopClass E (Path.refl x) 2 = 1 := by
    unfold iterLoopClass
    rw [hiter]
    rfl
  have hnorm : normalizedClass 2 0 a 1 = 1 := by
    apply HomotopyGroup.pi1MulEquivFundamentalGroup.injective
    unfold normalizedClass
    rw [piOne_basepointChange_fundamental]
    change FundamentalGroup.fundamentalGroupMulEquivOfPath (backtrackPath 2 0 a)
      (HomotopyGroup.pi1MulEquivFundamentalGroup (1 : HomotopyGroup (Fin 1) _ _)) = _
    simp only [map_one]
  have hshift : frontShift (E.rb 2) 2 1 = 1 := by
    change frontShift (E.rb 2) 2 ⟦GenLoop.const⟧ = ⟦GenLoop.const⟧
    rw [frontShift_mk]
    exact congrArg Quotient.mk'' (GenLoop.ext _ _ fun _ ↦ rfl)
  unfold stableTrace stableStage translatedStage
  rw [hclass, show iterPoint E x (1 + 1) = a from rfl, hnorm, hshift]
  exact map_zero _

end StableAdams.PLocalStableAdamsConjecture.GammaBinary
