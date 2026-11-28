module

public import StableAdams.AlgebraicTopology.Spectra.Sequential.MappingTorus.ClosedLoopClass
public import StableAdams.AlgebraicTopology.Spectra.Sequential.OmegaSpectrum.Replacement.Functor
public import StableAdams.AlgebraicTopology.Spectra.Sequential.HomotopyCoequalizer.Cylinder.ToCoequalizer
import StableAdams.AlgebraicTopology.Spectra.Sequential.OmegaSpectrum.Replacement
import StableAdams.AlgebraicTopology.Spectra.Sequential.HomotopyCoequalizer.Cylinder.Invariance
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Limits Opposite Simplicial Topology StableAdams.GammaSpaceHomotopyTheory
open scoped unitInterval Topology.Homotopy
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
universe u
noncomputable section
namespace StableAdams.MappingTorusLoopClass
open PtSSet Spectrum StableAdams.SequentialMappingCone.SequentialCone StableAdams.SequentialMappingCone.OrderedStableSuspension
  StableAdams.FreeSequentialSpectra StableAdams.SuspensionSpectrumHomEquiv StableAdams.HomotopyCoequalizerCylinder

def omegaCylinder (E : Spectrum.{u}) (f : E ⟶ E) :
    parallelCylinder (𝟙 E) f ⟶ parallelCylinder (𝟙 (qFunctor.obj E)) (qFunctor.map f) :=
  cylinderMap E.qUnitHom E.qUnitHom (by simp) (qUnitNat.naturality f)

theorem omegaCylinder_weak (E : Spectrum.{u}) (f : E ⟶ E) :
    IsStableWeakEquivalence (omegaCylinder E f) :=
  StableAdams.SequentialDerivedCoequalizer.cylinderMap_weak _ _ _ _
    (OmegaSpectrumReplacement.isStableWeakEquivalence_qUnitHom E) (OmegaSpectrumReplacement.isStableWeakEquivalence_qUnitHom E)

instance omegaCylinder_group_iso (E : Spectrum.{u}) (f : E ⟶ E) (q : ℤ) :
    IsIso (stableHomotopyGroupMap (omegaCylinder E f) q) := omegaCylinder_weak E f q

def replacementTrace (E : Spectrum.{u}) (f : E ⟶ E)
    (x : ((qFunctor.obj E).E 0).obj (op ⦋0⦌))
    (c : (toSSet.obj ((qFunctor.obj E).E 0)).Edge (((qFunctor.map f).f 0).app _ x) x) :
    (parallelCylinder (𝟙 E) f).stableHomotopyGroup 1 :=
  inv (stableHomotopyGroupMap (omegaCylinder E f) 1) (closedTrace (qFunctor.map f) x c)

theorem omegaCylinder_replacement (E : Spectrum.{u}) (f : E ⟶ E)
    (x : ((qFunctor.obj E).E 0).obj (op ⦋0⦌))
    (c : (toSSet.obj ((qFunctor.obj E).E 0)).Edge (((qFunctor.map f).f 0).app _ x) x) :
    stableHomotopyGroupMap (omegaCylinder E f) 1 (replacementTrace E f x c) =
      closedTrace (qFunctor.map f) x c := by
  change (inv (stableHomotopyGroupMap (omegaCylinder E f) 1) ≫ stableHomotopyGroupMap (omegaCylinder E f) 1) _ = _
  rw [IsIso.inv_hom_id]
  rfl

end StableAdams.MappingTorusLoopClass
