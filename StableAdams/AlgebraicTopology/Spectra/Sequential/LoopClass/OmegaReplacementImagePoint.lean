module

public import StableAdams.AlgebraicTopology.Spectra.Sequential.LoopClass.OmegaReplacement
public import StableAdams.AlgebraicTopology.Spectra.Sequential.LoopClass.OmegaReplacementNaturality
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Replacement maps at a common actual image point

The ordered replacement trace identifies actual induced fundamental-group maps
with the original degree-one stable map, including explicit image-point casts.
-/

open CategoryTheory Topology Simplicial StableAdams.GammaSpaceHomotopyTheory
open StableAdams.GammaSpaceHomotopyTheory.Spectrum StableAdams.GammaSpaceHomotopyTheory.PtSSet StableAdams.MappingTorusLoopClass
open scoped Topology.Homotopy
noncomputable section
universe u
set_option autoImplicit false

namespace StableAdams.ArithmeticFractureSquare.ClassicalAdams.SequentialTrace

variable {E F : Spectrum.{u}}

/-- The actual replacement group map with its target at a specified ordinary image point. -/
def replacementGroupMapOfEq (f : E ⟶ F) (x : |toSSet.obj (E.E 0)|)
    {y : |toSSet.obj (F.E 0)|} (h : (realMap f 0).f x = y) :
    FundamentalGroup (|toSSet.obj (E.qSpectrum.E 0)|) (replacementPoint E x) →*
      FundamentalGroup (|toSSet.obj (F.qSpectrum.E 0)|) (replacementPoint F y) :=
  FundamentalGroup.mapOfEq (realMap (qMapHom f) 0).f
    ((replacementPoint_naturality f x).trans (congrArg (replacementPoint F) h))

/-- Explicit ordinary image-point casts preserve the entire ordered replacement trace square. -/
theorem replacementTraceEquiv_naturalityOfEq (f : E ⟶ F) (x : |toSSet.obj (E.E 0)|)
    {y : |toSSet.obj (F.E 0)|} (h : (realMap f 0).f x = y)
    (a : FundamentalGroup (|toSSet.obj (E.qSpectrum.E 0)|) (replacementPoint E x)) :
    replacementTraceEquiv F y (replacementGroupMapOfEq f x h a) =
      Multiplicative.ofAdd (stableHomotopyGroupMap f 1 (Multiplicative.toAdd (replacementTraceEquiv E x a))) := by
  subst y
  exact replacementTraceEquiv_naturality f x a

end StableAdams.ArithmeticFractureSquare.ClassicalAdams.SequentialTrace
