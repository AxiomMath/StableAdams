module

public import StableAdams.AlgebraicTopology.Spectra.Sequential.MappingTorus.SphereParameter
public import StableAdams.AlgebraicTopology.Spectra.Sequential.MappingTorus.ClosedLoop
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Limits Opposite Simplicial StableAdams.GammaSpaceHomotopyTheory
set_option backward.isDefEq.respectTransparency false
universe u
noncomputable section
namespace StableAdams.MappingTorusLoopClass
open PtSSet Spectrum StableAdams.SequentialMappingCone.SequentialCone StableAdams.SequentialMappingCone.OrderedStableSuspension
  StableAdams.FreeSequentialSpectra StableAdams.FreeSequentialSpectra.TwoEdges StableAdams.SuspensionSpectrumHomEquiv

theorem collapsed_first {R : Spectrum.{u}} (x : (R.E 0).obj (op ⦋0⦌)) :
    tensorMapRight StableAdams.FreeSequentialSpectra.sphere (first (Equiv.swap 0 1)) ≫
      freeParameter O ≫ basedCollapsed x =
      tensorMapLeft (sphereMap x) interval ≫ positiveInterval R := by
  rw [freeParameter, ← Category.assoc, parameter_pre, parameter_post]
  apply (Enriched.baseEquiv interval ptS0 (suspension R)).injective
  apply NatTrans.ext
  funext k
  apply PointedSmash.hom_ext
  intro b o
  obtain ⟨b⟩ := b
  cases b
  · simp only [show (⟨false⟩ : ULift.{u} Bool) = (ptS0.obj k).point from rfl,
      PointedSmash.mk_point_left, Pointed.Hom.map_point]
  · cases o with
    | none =>
      simp only [show (none : Option (interval.obj k)) = ((plus.obj interval).obj k).point from rfl,
        PointedSmash.mk_point_right, Pointed.Hom.map_point]
    | some t => exact basedCollapsed_first x k t

theorem collapsed_second {R : Spectrum.{u}} (x : (R.E 0).obj (op ⦋0⦌)) :
    tensorMapRight StableAdams.FreeSequentialSpectra.sphere (second (Equiv.swap 0 1)) ≫
      freeParameter O ≫ basedCollapsed x =
      toZero (tensor StableAdams.FreeSequentialSpectra.sphere interval) ≫ fromZero (suspension R) := by
  rw [freeParameter, ← Category.assoc, parameter_pre, parameter_post]
  apply (Enriched.baseEquiv interval ptS0 (suspension R)).injective
  apply NatTrans.ext
  funext k
  apply PointedSmash.hom_ext
  intro b o
  obtain ⟨b⟩ := b
  cases b
  · simp only [show (⟨false⟩ : ULift.{u} Bool) = (ptS0.obj k).point from rfl,
      PointedSmash.mk_point_left, Pointed.Hom.map_point]
  · cases o with
    | none =>
      simp only [show (none : Option (interval.obj k)) = ((plus.obj interval).obj k).point from rfl,
        PointedSmash.mk_point_right, Pointed.Hom.map_point]
    | some t => exact basedCollapsed_second x k t

theorem closedFamily_collapse {R : Spectrum.{u}} (f : R ⟶ R)
    (x : (R.E 0).obj (op ⦋0⦌))
    (c : (toSSet.obj (R.E 0)).Edge ((f.f 0).app _ x) x) :
    closedFamily f x c ≫ collapse (𝟙 R) f =
      freeParameter O ≫ basedCollapsed x := by
  apply homEquiv.injective
  apply pushout.hom_ext
  · change first (Equiv.swap 0 1) ≫ homEquiv _ =
      first (Equiv.swap 0 1) ≫ homEquiv _
    rw [← homEquiv_naturality_left, ← homEquiv_naturality_left]
    apply congrArg homEquiv
    rw [← Category.assoc, closedFamily_first, intervalFamily_collapse, collapsed_first]
  · change second (Equiv.swap 0 1) ≫ homEquiv _ =
      second (Equiv.swap 0 1) ≫ homEquiv _
    rw [← homEquiv_naturality_left, ← homEquiv_naturality_left]
    apply congrArg homEquiv
    rw [← Category.assoc, closedFamily_second, closingFamily_collapse, collapsed_second]

end StableAdams.MappingTorusLoopClass
