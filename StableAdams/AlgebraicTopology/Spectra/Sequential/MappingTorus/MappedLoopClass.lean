module

public import StableAdams.Topology.Homotopy.MappingTorus.Winding
public import StableAdams.AlgebraicTopology.Spectra.Sequential.LoopClass.StabilizationHom
import Mathlib.CategoryTheory.Shift.Basic
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Ordered traces of maps from a closed mapping torus

An actual continuous map sends every loop class to its winding multiple of the
full positive-loop image when the original vertex space is simply connected.
-/

open CategoryTheory Topology Simplicial StableAdams.GammaSpaceHomotopyTheory
open StableAdams.GammaSpaceHomotopyTheory.PtSSet StableAdams.GammaSpaceHomotopyTheory.Spectrum StableAdams.MappingTorusLoopClass
open scoped unitInterval Topology.Homotopy
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
universe u v
namespace StableAdams.ArithmeticFractureSquare.ClassicalAdams.ClosedMappingTorus

variable {X : Type v} [TopologicalSpace X] (f : C(X, X))
  (S : Spectrum.{u}) (g : C(Torus f, |toSSet.obj (S.E 0)|)) (x : X)

/-- The ordered trace homomorphism of an actual continuous map on the original torus. -/
def mappedTraceHom : FundamentalGroup (Torus f) (vertex f x) →*
    Multiplicative (S.stableHomotopyGroup 1) :=
  (SequentialTrace.traceHom S (g (vertex f x))).comp
    (FundamentalGroup.mapOfEq g (x := vertex f x) rfl)

/-- The class of an actual mapped loop evaluates to its original ordered stable trace. -/
theorem mappedTraceHom_loop (p : Path (vertex f x) (vertex f x)) :
    mappedTraceHom f S g x (FundamentalGroup.fromPath ⟦p⟧) =
      Multiplicative.ofAdd (stableTrace S (p.map g.continuous)) := by
  rw [mappedTraceHom, MonoidHom.comp_apply, FundamentalGroup.mapOfEq_apply]
  change SequentialTrace.traceHom S (g (vertex f x))
    (FundamentalGroup.fromPath ⟦p.map g.continuous⟧) = _
  exact SequentialTrace.traceHom_loop S _

/-- The full positive-loop image determines the mapped trace of every original winding class. -/
theorem mappedTraceHom_winding [SimplyConnectedSpace X] (c : Path (f x) x)
    (p : FundamentalGroup (Torus f) (vertex f x)) :
    Multiplicative.toAdd (mappedTraceHom f S g x p) =
      (windingEquiv f x p).toAdd • stableTrace S ((loop f x c).map g.continuous) := by
  let w := windingEquiv f x
  let H := mappedTraceHom f S g x
  have hgen : w.symm (Multiplicative.ofAdd (1 : ℤ)) =
      FundamentalGroup.fromPath ⟦loop f x c⟧ :=
    w.injective ((w.apply_symm_apply _).trans (windingEquiv_loop f x c).symm)
  have hpow := MonoidHom.apply_mint _ (H.comp w.symm.toMonoidHom) (w p)
  change H (w.symm (w p)) = H (w.symm (Multiplicative.ofAdd (1 : ℤ))) ^ (w p).toAdd at hpow
  rw [w.symm_apply_apply, hgen] at hpow
  have h := congrArg Multiplicative.toAdd hpow
  rw [toAdd_zpow, mappedTraceHom_loop] at h
  exact h

/-- Every actual closed path has its winding multiple of the entire positive mapped loop. -/
theorem mappedPath_stableTrace_winding [SimplyConnectedSpace X] (c : Path (f x) x)
    (p : Path (vertex f x) (vertex f x)) :
    stableTrace S (p.map g.continuous) =
      (windingEquiv f x (FundamentalGroup.fromPath ⟦p⟧)).toAdd •
        stableTrace S ((loop f x c).map g.continuous) := by
  have h := mappedTraceHom_winding f S g x c (FundamentalGroup.fromPath ⟦p⟧)
  rw [mappedTraceHom_loop] at h
  exact h

end StableAdams.ArithmeticFractureSquare.ClassicalAdams.ClosedMappingTorus
