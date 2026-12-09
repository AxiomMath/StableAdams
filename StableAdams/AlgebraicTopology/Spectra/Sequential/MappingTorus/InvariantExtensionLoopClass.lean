module

public import StableAdams.AlgebraicTopology.Spectra.Sequential.MappingTorus.InvariantExtension
import StableAdams.AlgebraicTopology.Spectra.Sequential.LoopClass.Naturality
import StableAdams.AlgebraicTopology.Spectra.Sequential.LoopClass.StabilizationHom
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Closing-path evaluation of invariant spectral extensions

The specified invariant extension sends the positive cylinder interval to a constant path and
retains the actual closing path, including its endpoint transport and ordered stable trace.
-/

open CategoryTheory Limits Opposite Simplicial MonoidalCategory Topology StableAdams.GammaSpaceHomotopyTheory
open StableAdams.GammaSpaceHomotopyTheory.PtSSet StableAdams.GammaSpaceHomotopyTheory.Spectrum StableAdams.MappingTorusLoopClass StableAdams.SuspensionSpectrumHomEquiv
open StableAdams.FreeSequentialSpectra StableAdams.HomotopyCoequalizerCylinder
open scoped unitInterval Topology.Homotopy

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false

namespace StableAdams.ArithmeticFractureSquare.ClassicalAdams.ClosedMappingTorus

universe u
variable {R S : Spectrum.{u}} (f : R ⟶ R) (j : R ⟶ S) (hj : f ≫ j = j)

/-- The original closing path after the invariant map, based at its original image vertex. -/
def invariantClosingLoop (x : SSet.toTop.obj (toSSet.obj (R.E 0)))
    (c : Path (realizedEnd (toSSet.map (f.f 0)) x) x) :
    Path (realizedSpectrumMap j x) (realizedSpectrumMap j x) :=
  (c.map (realizedSpectrumMap j).continuous).cast
    (realizedSpectrumMap_invariant f j hj x).symm rfl

/-- The realized invariant extension removes only the initial constant interval segment. -/
theorem spectrumInvariantExtension_loop
    (x : SSet.toTop.obj (toSSet.obj (R.E 0)))
    (c : Path (realizedEnd (toSSet.map (f.f 0)) x) x) :
    Path.Homotopic
      ((((loop (realizedEnd (toSSet.map (f.f 0))) x c).map
        (spectrumCompare f).continuous).map
        (realizedSpectrumMap (spectrumInvariantExtension f j hj)).continuous).cast
        (spectrumInvariantExtension_vertex f j hj x).symm
        (spectrumInvariantExtension_vertex f j hj x).symm)
      (invariantClosingLoop f j hj x c) := by
  have he :
      ((((loop (realizedEnd (toSSet.map (f.f 0))) x c).map
        (spectrumCompare f).continuous).map
        (realizedSpectrumMap (spectrumInvariantExtension f j hj)).continuous).cast
        (spectrumInvariantExtension_vertex f j hj x).symm
        (spectrumInvariantExtension_vertex f j hj x).symm) =
      (loop (realizedEnd (toSSet.map (f.f 0))) x c).map
        (descInvariant (realizedEnd (toSSet.map (f.f 0))) (realizedSpectrumMap j)
          (realizedSpectrumMap_invariant f j hj)).continuous := by
    apply Path.ext
    funext t
    exact ContinuousMap.congr_fun (spectrumInvariantExtension_compare f j hj) _
  rw [he]
  exact descInvariant_loop (realizedEnd (toSSet.map (f.f 0))) (realizedSpectrumMap j)
    (realizedSpectrumMap_invariant f j hj) x c

private theorem trace_homotopic (S : Spectrum.{u})
    {x : SSet.toTop.obj (toSSet.obj (S.E 0))} {p q : Path x x}
    (h : Path.Homotopic p q) : stableTrace S p = stableTrace S q := by
  apply Multiplicative.ofAdd.injective
  rw [← SequentialTrace.traceHom_loop, ← SequentialTrace.traceHom_loop]
  exact congrArg (SequentialTrace.traceHom S x)
    (congrArg FundamentalGroup.fromPath (Path.Homotopic.Quotient.eq.mpr h))

/-- The strict extension sends the entire stabilized torus trace to the closing-path trace. -/
theorem spectrumInvariantExtension_stableTrace
    (x : SSet.toTop.obj (toSSet.obj (R.E 0)))
    (c : Path (realizedEnd (toSSet.map (f.f 0)) x) x) :
    stableHomotopyGroupMap (spectrumInvariantExtension f j hj) 1
      (stableTrace (parallelCylinder (𝟙 R) f)
        ((loop (realizedEnd (toSSet.map (f.f 0))) x c).map
          (spectrumCompare f).continuous)) =
      stableTrace S (invariantClosingLoop f j hj x c) := by
  let p := (loop (realizedEnd (toSSet.map (f.f 0))) x c).map
    (spectrumCompare f).continuous
  let q := (p.map (realizedSpectrumMap (spectrumInvariantExtension f j hj)).continuous).cast
    (spectrumInvariantExtension_vertex f j hj x).symm
    (spectrumInvariantExtension_vertex f j hj x).symm
  have hnat := stableTrace_map (spectrumInvariantExtension f j hj) p
  have hcast : stableTrace S (p.map (realMap (spectrumInvariantExtension f j hj) 0).f.continuous) =
      stableTrace S q := stableTrace_ext S _ q (fun _ => rfl)
  exact hnat.trans (hcast.trans
    (trace_homotopic S (spectrumInvariantExtension_loop f j hj x c)))

end StableAdams.ArithmeticFractureSquare.ClassicalAdams.ClosedMappingTorus
