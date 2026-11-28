module

public import StableAdams.AlgebraicTopology.Spectra.Sequential.StableHomotopyGroup.SphereGenerator.TwoEdgeCircleClass
public import StableAdams.AlgebraicTopology.SimplicialSet.Circle.TwoEdgeRealizationPaths
public import StableAdams.AlgebraicTopology.Spectra.Sequential.LoopClass.Basic
import Mathlib.Tactic.Linter.HaveILetI
import StableAdams.AlgebraicTopology.Spectra.Sequential.LoopClass.BasedLoop
import StableAdams.AlgebraicTopology.Spectra.Sequential.LoopClass.Naturality
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Limits Topology Simplicial StableAdams.GammaSpaceHomotopyTheory
open scoped unitInterval Topology.Homotopy
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
set_option maxHeartbeats 1200000
universe u
noncomputable section
namespace StableAdams.MappingTorusLoopClass
open PtSSet Spectrum StableAdams.ArithmeticFractureSquare.Serre StableAdams.LevelToStableHomotopyGroup StableAdams.TwoEdgeCircle
  StableAdams.FreeSequentialSpectra StableAdams.FreeSequentialSpectra.TwoEdges

theorem stableTrace_ext (E : Spectrum.{u}) {x y : |toSSet.obj (E.E 0)|}
    (p : Path x x) (q : Path y y) (h : ∀ t, p t = q t) :
    stableTrace E p = stableTrace E q := by
  have hx : x = y := p.source.symm.trans ((h 0).trans q.source)
  subst y
  have hp : p = q := Path.ext (funext h)
  rw [hp]

theorem pathCube_homotopic {X : Type u} [TopologicalSpace X] {x : X}
    {p q : Path x x} (H : p.Homotopy q) :
    GenLoop.Homotopic ((genLoopEquivOfUnique (Fin 1)).symm p)
      ((genLoopEquivOfUnique (Fin 1)).symm q) := by
  apply (hcls_eq_iff _ _).mp
  apply (homotopyGroupEquivFundamentalGroupOfUnique (Fin 1)).injective
  change FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk ((genLoopEquivOfUnique (Fin 1))
      ((genLoopEquivOfUnique (Fin 1)).symm p))) =
    FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk ((genLoopEquivOfUnique (Fin 1))
      ((genLoopEquivOfUnique (Fin 1)).symm q)))
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  exact congrArg _ (Path.Homotopic.Quotient.eq.2 ⟨H⟩)

theorem stableTrace_based_homotopy (E : Spectrum.{u})
    {p q : Path (E.rb 0) (E.rb 0)} (H : p.Homotopy q) :
    stableTrace E p = stableTrace E q := by
  rw [stableTrace_based, stableTrace_based]
  exact congrArg (levelToOrdered E 0 1) (Quotient.sound (pathCube_homotopic H))

def freeTrace (K : PtSSet.{u}) (p : Path (realBase K) (realBase K)) :
    (freeZero K).stableHomotopyGroup 1 :=
  stableTrace (freeZero K) (x := realBase K) p

theorem freeTrace_map {K L : PtSSet.{u}} (f : K ⟶ L)
    (p : Path (realBase K) (realBase K)) :
    stableHomotopyGroupMap (StableAdams.FreeSequentialSpectra.freeZeroMap f) 1 (freeTrace K p) =
      freeTrace L (pointedPathMap f p) := by
  have hn := stableTrace_map (StableAdams.FreeSequentialSpectra.freeZeroMap f)
    (x := realBase K) p
  refine hn.trans ?_
  exact stableTrace_ext (freeZero L) _ _ (fun _ => rfl)

theorem freeTrace_homotopy (K : PtSSet.{u})
    {p q : Path (realBase K) (realBase K)} (H : p.Homotopy q) :
    freeTrace K p = freeTrace K q :=
  stableTrace_based_homotopy (freeZero K) H

theorem freeTrace_level (K : PtSSet.{u}) (p : Path (realBase K) (realBase K)) :
    freeTrace K p =
      levelToOrdered (freeZero K) 0 1 ⟦(genLoopEquivOfUnique (Fin 1)).symm p⟧ :=
  stableTrace_based (freeZero K) p

theorem oppositeTrace_collapse :
    stableHomotopyGroupMap (StableAdams.FreeSequentialSpectra.freeZeroMap cO.{u}) 1
      (freeTrace O oppositeLoop) = StableAdams.SphereSpectrumGenerator.circleClass := by
  refine (freeTrace_map cO oppositeLoop).trans ?_
  rw [freeTrace_homotopy ptCircle opposite_cO_homotopy, freeTrace_level]
  rfl

theorem oppositeTrace_eq_betaO :
    freeTrace O.{u} oppositeLoop = StableAdams.SphereSpectrumGenerator.betaO := by
  let f := stableHomotopyGroupMap (StableAdams.FreeSequentialSpectra.freeZeroMap cO.{u}) 1
  letI : IsIso f := StableAdams.SphereSpectrumGenerator.freeCircleCollapse_weak 1
  apply (ConcreteCategory.bijective_of_isIso f).1
  exact oppositeTrace_collapse.trans StableAdams.SphereSpectrumGenerator.betaO_collapse.symm

end StableAdams.MappingTorusLoopClass
