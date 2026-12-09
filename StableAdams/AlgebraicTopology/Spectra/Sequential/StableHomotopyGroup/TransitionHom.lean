module

public import StableAdams.Topology.Homotopy.HomotopyGroup.LoopMapWeakEquivalence
public import StableAdams.AlgebraicTopology.Spectra.Sequential.OmegaSpectrum.StableIffLevelEquivalence
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Limits
open scoped Topology.Homotopy Simplicial

namespace StableAdams.LevelToStableHomotopyGroup

open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.Spectrum StableAdams.GammaSpaceHomotopyTheory.RelativeCategoryHammocks
open StableAdams.GammaSpaceHomotopyTheory.PuncturedCellRetraction.LoopSpaceHomotopyGroupShift

universe u
noncomputable section

theorem suspMap_zero_eq (E : Spectrum.{u}) (n : ℕ) :
    E.suspMap n 0 =
      (LoopWeak.unitFinEquiv (E.rb (n + 1))) ∘
      (LoopWeak.pathComponentsEquiv (E.rb (n + 1))) ∘
      zerothMap (E.realAdjoint n) ∘ HomotopyGroup.pi0EquivZerothHomotopy := by
  funext a
  induction a using Quotient.inductionOn with
  | h p =>
    apply congrArg Quotient.mk''
    apply Subtype.ext
    ext t
    change E.realStruct n (p (Fin.init t), t (Fin.last 0)) =
      E.realStruct n (p 0, t 0)
    rw [show Fin.init t = (0 : Fin 0 → unitInterval) from Subsingleton.elim _ _]
    rfl

theorem bijective_suspMap_all {E : Spectrum.{u}} (hE : E.IsOmegaSpectrum)
    (n m : ℕ) : Function.Bijective (E.suspMap n m) := by
  cases m with
  | zero =>
    rw [suspMap_zero_eq]
    exact (LoopWeak.unitFinEquiv _).bijective.comp
      ((LoopWeak.pathComponentsEquiv _).bijective.comp
        (((hE n).1).comp HomotopyGroup.pi0EquivZerothHomotopy.bijective))
  | succ m => exact bijective_suspMap hE n m

def positiveSuspHom (E : Spectrum.{u}) (n k : ℕ) :
    HomotopyGroup (Fin (k + 1)) (|PtSSet.toSSet.obj (E.E n)|) (E.rb n) →*
      HomotopyGroup (Fin (k + 2)) (|PtSSet.toSSet.obj (E.E (n + 1))|) (E.rb (n + 1)) :=
  (loopShiftMulEquiv k (E.rb (n + 1))).toMonoidHom.comp
    (basedHomotopyGroupHom (E.realAdjoint n) (realAdjoint_base E n))

theorem positiveSuspHom_apply (E : Spectrum.{u}) (n k : ℕ)
    (a : HomotopyGroup (Fin (k + 1)) (|PtSSet.toSSet.obj (E.E n)|) (E.rb n)) :
    positiveSuspHom E n k a = E.suspMap n (k + 1) a := by
  rw [suspMap_eq]
  rfl

end
end StableAdams.LevelToStableHomotopyGroup
