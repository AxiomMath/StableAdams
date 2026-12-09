module

public import StableAdams.AlgebraicTopology.Spectra.Sequential.LoopClass.OmegaReplacement
import Mathlib.CategoryTheory.Shift.Basic
import StableAdams.AlgebraicTopology.Spectra.Sequential.LoopClass.Naturality
import StableAdams.AlgebraicTopology.Spectra.Sequential.LoopClass.FreeSpectrum
import StableAdams.AlgebraicTopology.Spectra.Sequential.OmegaSpectrum.Replacement.Functor
import StableAdams.AlgebraicTopology.Spectra.Sequential.StableHomotopyGroup.Functor
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Naturality of the ordered replacement trace

The actual sequential replacement map induces a fundamental-group map at the
unit-image points. Its ordered stable coordinate is the original spectrum map.
-/

open CategoryTheory Topology Simplicial StableAdams.GammaSpaceHomotopyTheory
open StableAdams.GammaSpaceHomotopyTheory.Spectrum StableAdams.GammaSpaceHomotopyTheory.PtSSet StableAdams.MappingTorusLoopClass
open scoped Topology.Homotopy
noncomputable section
universe u
set_option autoImplicit false

namespace StableAdams.ArithmeticFractureSquare.ClassicalAdams.SequentialTrace

variable {E F : Spectrum.{u}}

/-- Ordered trace commutes with a spectrum map and its specified image-point equality. -/
theorem traceHom_mapOfEq (f : E ⟶ F) (x : |toSSet.obj (E.E 0)|)
    {y : |toSSet.obj (F.E 0)|} (h : (realMap f 0).f x = y)
    (a : FundamentalGroup (|toSSet.obj (E.E 0)|) x) :
    traceHom F y (FundamentalGroup.mapOfEq (realMap f 0).f h a) =
      Multiplicative.ofAdd (stableHomotopyGroupMap f 1 (Multiplicative.toAdd (traceHom E x a))) := by
  obtain ⟨a⟩ := a
  induction a using Quotient.inductionOn with
  | h p =>
    have hm := FundamentalGroup.mapOfEq_apply (realMap f 0).f h
      (FundamentalGroup.fromPath ⟦p⟧)
    change traceHom F y (FundamentalGroup.mapOfEq (realMap f 0).f h
      (FundamentalGroup.fromPath ⟦p⟧)) = _
    rw [hm]
    change traceHom F y
      (FundamentalGroup.fromPath ⟦(p.map (realMap f 0).f.continuous).cast h.symm h.symm⟧) = _
    exact (traceHom_loop F ((p.map (realMap f 0).f.continuous).cast h.symm h.symm)).trans
      ((congrArg Multiplicative.ofAdd
        ((stableTrace_ext F (p.map (realMap f 0).f.continuous)
          ((p.map (realMap f 0).f.continuous).cast h.symm h.symm) (fun _ => rfl)).symm.trans
            (stableTrace_map f p).symm)).trans
        (congrArg (fun z => Multiplicative.ofAdd (stableHomotopyGroupMap f 1 (Multiplicative.toAdd z)))
          (traceHom_loop E p).symm))

/-- The actual stable equivalences of the units commute with the functorial replacement map. -/
theorem replacementStableEquiv_naturality (f : E ⟶ F) (a : E.stableHomotopyGroup 1) :
    replacementStableEquiv F (stableHomotopyGroupMap f 1 a) =
      stableHomotopyGroupMap (qMapHom f) 1 (replacementStableEquiv E a) := by
  have h := qUnitNat.naturality f
  change f ≫ F.qUnitHom = E.qUnitHom ≫ qMapHom f at h
  change stableHomotopyGroupMap F.qUnitHom 1 (stableHomotopyGroupMap f 1 a) =
    stableHomotopyGroupMap (qMapHom f) 1 (stableHomotopyGroupMap E.qUnitHom 1 a)
  exact ConcreteCategory.congr_hom
    (((stableHomotopyGroupMap_comp f F.qUnitHom 1).symm.trans
      (congrArg (fun m => stableHomotopyGroupMap m 1) h)).trans
        (stableHomotopyGroupMap_comp E.qUnitHom (qMapHom f) 1)) a

/-- Replacement carries the actual image point to the image of its actual unit. -/
theorem replacementPoint_naturality (f : E ⟶ F) (x : |toSSet.obj (E.E 0)|) :
    (realMap (qMapHom f) 0).f (replacementPoint E x) =
      replacementPoint F ((realMap f 0).f x) := by
  have h := qUnitNat.naturality f
  change f ≫ F.qUnitHom = E.qUnitHom ≫ qMapHom f at h
  have hr := (Spectrum.realMap_comp f F.qUnitHom 0).symm.trans
    ((congrArg (fun m => realMap m 0) h).trans
      (Spectrum.realMap_comp E.qUnitHom (qMapHom f) 0))
  exact (congrArg (fun m => m.f x) hr).symm

/-- The map of replacement fundamental groups at the specified actual unit-image points. -/
def replacementGroupMap (f : E ⟶ F) (x : |toSSet.obj (E.E 0)|) :
    FundamentalGroup (|toSSet.obj (E.qSpectrum.E 0)|) (replacementPoint E x) →*
      FundamentalGroup (|toSSet.obj (F.qSpectrum.E 0)|)
        (replacementPoint F ((realMap f 0).f x)) :=
  FundamentalGroup.mapOfEq (realMap (qMapHom f) 0).f (replacementPoint_naturality f x)

/-- The replacement trace coordinate is inverted by the actual stable map of the unit. -/
theorem replacementTraceEquiv_stable (x : |toSSet.obj (E.E 0)|)
    (a : FundamentalGroup (|toSSet.obj (E.qSpectrum.E 0)|) (replacementPoint E x)) :
    replacementStableEquiv E (Multiplicative.toAdd (replacementTraceEquiv E x a)) =
      Multiplicative.toAdd (traceHom E.qSpectrum (replacementPoint E x) a) := by
  change replacementStableEquiv E
    ((replacementStableEquiv E).symm
      (Multiplicative.toAdd (traceHom E.qSpectrum (replacementPoint E x) a))) = _
  exact (replacementStableEquiv E).apply_symm_apply _

/-- The whole actual replacement fundamental-group square commutes in original stable coordinates. -/
theorem replacementTraceEquiv_naturality (f : E ⟶ F) (x : |toSSet.obj (E.E 0)|)
    (a : FundamentalGroup (|toSSet.obj (E.qSpectrum.E 0)|) (replacementPoint E x)) :
    replacementTraceEquiv F ((realMap f 0).f x) (replacementGroupMap f x a) =
      Multiplicative.ofAdd (stableHomotopyGroupMap f 1 (Multiplicative.toAdd (replacementTraceEquiv E x a))) := by
  apply Multiplicative.toAdd.injective
  apply (replacementStableEquiv F).injective
  calc
    replacementStableEquiv F
        (Multiplicative.toAdd
          (replacementTraceEquiv F ((realMap f 0).f x) (replacementGroupMap f x a))) =
        Multiplicative.toAdd
          (traceHom F.qSpectrum (replacementPoint F ((realMap f 0).f x))
            (replacementGroupMap f x a)) := replacementTraceEquiv_stable _ _
    _ = stableHomotopyGroupMap (qMapHom f) 1
        (Multiplicative.toAdd (traceHom E.qSpectrum (replacementPoint E x) a)) :=
      congrArg Multiplicative.toAdd
        (traceHom_mapOfEq (qMapHom f) (replacementPoint E x)
          (replacementPoint_naturality f x) a)
    _ = stableHomotopyGroupMap (qMapHom f) 1
        (replacementStableEquiv E (Multiplicative.toAdd (replacementTraceEquiv E x a))) :=
      congrArg (stableHomotopyGroupMap (qMapHom f) 1) (replacementTraceEquiv_stable x a).symm
    _ = replacementStableEquiv F
        (stableHomotopyGroupMap f 1 (Multiplicative.toAdd (replacementTraceEquiv E x a))) :=
      (replacementStableEquiv_naturality f _).symm

end StableAdams.ArithmeticFractureSquare.ClassicalAdams.SequentialTrace
