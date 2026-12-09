module

public import StableAdams.AlgebraicTopology.Spectra.Sequential.LoopClass.Basic
public import StableAdams.AlgebraicTopology.Spectra.Sequential.StableHomotopyGroup.LevelToStable
import StableAdams.AlgebraicTopology.Spectra.Sequential.LoopClass.UnitReparametrization
import StableAdams.AlgebraicTopology.Spectra.Sequential.StableHomotopyGroup.SphereGenerator.SuspensionClass
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Limits Topology Simplicial StableAdams.GammaSpaceHomotopyTheory
open scoped unitInterval Topology.Homotopy
set_option backward.isDefEq.respectTransparency false
universe u
noncomputable section
namespace StableAdams.MappingTorusLoopClass
open PtSSet Spectrum StableAdams.ArithmeticFractureSquare.Serre StableAdams.LevelToStableHomotopyGroup
  StableAdams.SequentialMappingCone.OrderedStableSuspension

theorem normalizedClass_of_zero {X : Type u} [TopologicalSpace X] {x : X}
    (n : ℕ) [NeZero n] (i : Fin n) (a : Ω^ (Fin n) X x) (ha : a = GenLoop.const)
    (b : HomotopyGroup (Fin 1) (Ω^ (Fin n) X x) a) :
    normalizedClass n i a b = StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (ContinuousMap.id _) ha b := by
  subst a
  rw [normalizedClass_const, StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map_id_apply]

theorem iterPoint_base (E : Spectrum.{u}) (n : ℕ) :
    iterPoint E (E.rb 0) n = GenLoop.const := match n with
  | 0 => by apply GenLoop.ext; intro t; rfl
  | n+1 => by
    change suspensionLoops E n n (iterPoint E (E.rb 0) n) = _
    rw [iterPoint_base E n, suspensionLoops_const]

def basedIterLoop (E : Spectrum.{u}) (p : Path (E.rb 0) (E.rb 0)) (n : ℕ) :
    Path (GenLoop.const : Ω^ (Fin n) (|toSSet.obj (E.E n)|) (E.rb n)) GenLoop.const :=
  (iterLoop E p n).cast (iterPoint_base E n).symm (iterPoint_base E n).symm

def basedFrontClass (E : Spectrum.{u}) (p : Path (E.rb 0) (E.rb 0)) (n : ℕ) :
    HomotopyGroup (Fin (n+1)) (|toSSet.obj (E.E n)|) (E.rb n) :=
  frontShift (E.rb n) n ⟦(genLoopEquivOfUnique (Fin 1)).symm (basedIterLoop E p n)⟧

theorem translatedStage_base (E : Spectrum.{u}) (p : Path (E.rb 0) (E.rb 0)) (r : ℕ) :
    translatedStage E p r = basedFrontClass E p (r+1) := by
  unfold translatedStage
  rw [normalizedClass_of_zero _ _ _ (iterPoint_base E (r+1))]
  apply congrArg (frontShift (E.rb (r+1)) (r+1))
  apply congrArg Quotient.mk''
  apply GenLoop.ext
  intro t
  rfl

theorem basedFrontClass_succ (E : Spectrum.{u}) (p : Path (E.rb 0) (E.rb 0)) (n : ℕ) :
    basedFrontClass E p (n+1) = E.suspMap n (n+1) (basedFrontClass E p n) := by
  unfold basedFrontClass
  rw [← frontShift_structure]
  apply congrArg (frontShift (E.rb (n+1)) (n+1))
  apply congrArg Quotient.mk''
  apply GenLoop.ext
  intro t
  rfl

theorem basedFrontClass_zero (E : Spectrum.{u}) (p : Path (E.rb 0) (E.rb 0)) :
    basedFrontClass E p 0 = ⟦(genLoopEquivOfUnique (Fin 1)).symm p⟧ := by
  apply congrArg Quotient.mk''
  apply GenLoop.ext
  intro t
  rfl

theorem stableTrace_based (E : Spectrum.{u}) (p : Path (E.rb 0) (E.rb 0)) :
    stableTrace E p =
      levelToOrdered E 0 1 ⟦(genLoopEquivOfUnique (Fin 1)).symm p⟧ := by
  unfold stableTrace stableStage
  rw [translatedStage_base, basedFrontClass_succ, basedFrontClass_succ, basedFrontClass_zero]
  unfold levelToOrdered
  rw [StableAdams.SphereSpectrumGenerator.tailLeg_original]
  rfl

end StableAdams.MappingTorusLoopClass
