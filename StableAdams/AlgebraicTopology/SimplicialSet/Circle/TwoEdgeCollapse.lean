module

public import StableAdams.AlgebraicTopology.SimplicialSet.Circle.OneEdgePushout
import StableAdams.AlgebraicTopology.SimplicialSet.WeakHomotopyEquivalence.PushoutGluing
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Limits Opposite Simplicial StableAdams.GammaSpaceHomotopyTheory
open StableAdams.SequentialMappingCone.SequentialCone StableAdams.FreeSequentialSpectra.TwoEdges

set_option backward.isDefEq.respectTransparency false

universe u
noncomputable section

namespace StableAdams.TwoEdgeCircle

@[simp] theorem comp_toPoint {X Y : SSet.{u}} (f : X ⟶ Y) :
    f ≫ toPoint Y = toPoint X :=
  SSet.stdSimplex.isTerminalObj₀.hom_ext _ _

theorem collapseFirst_pushout (e : Equiv.Perm (Fin 2)) :
    IsPushout (second.{u} e) (toPoint interval) (collapseFirstRaw e) circlePoint := by
  have outer : IsPushout (attachment.{u} e ≫ toPoint interval) endpointPairIncl circlePoint
      (first e ≫ collapseFirstRaw e) := by
    simpa only [first_collapseFirst, comp_toPoint] using circlePushout.{u}.flip
  exact (outer.of_left (constantCircle_eq.symm.trans (second_collapseFirst e).symm)
    (IsPushout.of_hasPushout endpointPairIncl.{u} (attachment e)).flip).flip

instance second_mono (e : Equiv.Perm (Fin 2)) : Mono (second.{u} e) := by
  exact Adhesive.mono_of_isPushout_of_mono_left
    (IsPushout.of_hasPushout endpointPairIncl.{u} (attachment e))

theorem collapseFirst_weak (e : Equiv.Perm (Fin 2)) :
    SSetW.IsWeakEquivalence (PtSSet.toSSet.map (collapseFirst.{u} e)) :=
  SimplicialModelFunctionComplex.isWeakEquivalence_of_isPushout_of_mono (collapseFirst_pushout e)
    interval_toPoint_weak

instance first_parallel_mono : Mono (first.{u} (Equiv.refl (Fin 2))) := by
  have : Mono (attachment.{u} (Equiv.refl (Fin 2))) := by
    dsimp [attachment]
    infer_instance
  exact Adhesive.mono_of_isPushout_of_mono_right
    (IsPushout.of_hasPushout endpointPairIncl.{u} (attachment (Equiv.refl (Fin 2))))

theorem cO_weak : SSetW.IsWeakEquivalence (PtSSet.toSSet.map cO.{u}) :=
  collapseFirst_weak _

theorem c₁_weak : SSetW.IsWeakEquivalence (PtSSet.toSSet.map c₁.{u}) :=
  collapseFirst_weak _

end StableAdams.TwoEdgeCircle
