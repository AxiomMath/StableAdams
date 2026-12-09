module

public import StableAdams.AlgebraicTopology.Spectra.Sequential.LoopClass.OmegaSpectrumEquiv
public import StableAdams.AlgebraicTopology.Spectra.Sequential.OmegaSpectrum.Replacement.Unit
public import Mathlib.CategoryTheory.Shift.Basic
public import StableAdams.AlgebraicTopology.Spectra.Sequential.LoopClass.Naturality
public import StableAdams.AlgebraicTopology.Spectra.Sequential.OmegaSpectrum.Replacement.IsOmegaSpectrum
public import StableAdams.AlgebraicTopology.Spectra.Sequential.OmegaSpectrum.Replacement.UnitStableEquivalence
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The ordered trace under spectrum replacement
-/

open CategoryTheory Topology Simplicial StableAdams.GammaSpaceHomotopyTheory
open StableAdams.GammaSpaceHomotopyTheory.Spectrum StableAdams.GammaSpaceHomotopyTheory.PtSSet StableAdams.MappingTorusLoopClass
open scoped Topology.Homotopy

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u
noncomputable section

namespace StableAdams.ArithmeticFractureSquare.ClassicalAdams.SequentialTrace

/-- The replacement target computes the first stable group before replacement. -/
def replacementStableEquiv (E : Spectrum.{u}) :
    E.stableHomotopyGroup 1 ≃+ E.qSpectrum.stableHomotopyGroup 1 :=
  letI := OmegaSpectrumReplacement.explicit_omega_stable_homotopy_isomorphism E 1
  (asIso (stableHomotopyGroupMap E.qUnitHom 1)).addCommGroupIsoToAddEquiv

@[simp] theorem replacementStableEquiv_apply (E : Spectrum.{u}) (a : E.stableHomotopyGroup 1) :
    replacementStableEquiv E a = stableHomotopyGroupMap E.qUnitHom 1 a := rfl

/-- The actual level-zero point after applying the sequential replacement unit. -/
abbrev replacementPoint (E : Spectrum.{u}) (x : |toSSet.obj (E.E 0)|) :
    |toSSet.obj (E.qSpectrum.E 0)| := (realMap E.qUnitHom 0).f x

/-- The first stable group computed from the component of the image of `x` in `Q E`. -/
def replacementTraceEquiv (E : Spectrum.{u}) (x : |toSSet.obj (E.E 0)|) :
    FundamentalGroup (|toSSet.obj (E.qSpectrum.E 0)|) (replacementPoint E x) ≃*
      Multiplicative (E.stableHomotopyGroup 1) :=
  (traceEquiv (OmegaSpectrumReplacement.explicit_omega_colimit_fibrancy E).2 (replacementPoint E x)).trans
    (replacementStableEquiv E).symm.toMultiplicative

/-- The replacement comparison pulls the stabilized class back to the original ordered trace. -/
theorem replacementTraceEquiv_map_loop (E : Spectrum.{u}) {x : |toSSet.obj (E.E 0)|}
    (p : Path x x) :
    replacementTraceEquiv E x
      (FundamentalGroup.fromPath ⟦p.map (realMap E.qUnitHom 0).f.continuous⟧) =
        Multiplicative.ofAdd (stableTrace E p) := by
  change (replacementStableEquiv E).symm.toMultiplicative
    (traceHom E.qSpectrum (replacementPoint E x)
      (FundamentalGroup.fromPath ⟦p.map (realMap E.qUnitHom 0).f.continuous⟧)) = _
  rw [traceHom_loop, ← stableTrace_map E.qUnitHom p, ← replacementStableEquiv_apply]
  exact congrArg Multiplicative.ofAdd ((replacementStableEquiv E).symm_apply_apply _)

end StableAdams.ArithmeticFractureSquare.ClassicalAdams.SequentialTrace
