module

public import Mathlib.Tactic.Linter.HaveILetI
public import StableAdams.AlgebraicTopology.GammaSpace.Special.PiZeroMonoid
public import StableAdams.AlgebraicTopology.GammaSpace.Spectrification.Parametrized
public import StableAdams.AlgebraicTopology.GammaSpace.Grouplike.Rectification
public import StableAdams.AlgebraicTopology.Picard.InvertibleObjects.FiberCore
public import StableAdams.AlgebraicTopology.Picard.GammaSpace.Special
import StableAdams.AlgebraicTopology.GammaSpace.Grouplike.OmegaSpectrum
import StableAdams.AlgebraicTopology.GammaSpace.Grouplike.Shift
import StableAdams.AlgebraicTopology.Spectra.Sequential.OmegaSpectrum.Replacement
import StableAdams.AlgebraicTopology.Picard.GammaSpace.Components
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Limits Simplicial Opposite
open StableAdams.SectionedFibrationClassification StableAdams.GammaSpaceHomotopyTheory SSet StableAdams.GammaSpaceHomotopyTheory.SegalSpectrification
open StableAdams.GammaSpaceHomotopyTheory.SegalSpectrification.CoherentGamma

namespace StableAdams.PicardGammaSpace.PicardSpectrum

noncomputable section
universe u

def componentConvention (A : GammaSpace.{u}) (hA : A.IsSpecial) :
    letI := GammaSpace.piZeroCommMonoid A hA
    (A.level 1).π₀ ≃* (lev (GrouplikeOmegaSpectrum.spB A hA) 1).π₀ := by
  letI := GammaSpace.piZeroCommMonoid A hA
  refine { Equiv.refl _ with map_mul' := ?_ }
  intro a b
  change GammaSpace.piZeroMul hA a b = pMul (GrouplikeOmegaSpectrum.spB A hA) a b
  obtain ⟨c, hc⟩ := (segπ₀ (GrouplikeOmegaSpectrum.spB A hA)).surjective (a, b)
  have he := hc
  rw [segπ₀_apply] at he
  obtain ⟨ha, hb⟩ := Prod.mk.inj he
  have hh := GammaSpace.piZeroMul_piZeroAct_proj hA c
  change GammaSpace.piZeroMul hA
    (mapπ₀ (projMap (GrouplikeOmegaSpectrum.spB A hA) 0) c)
    (mapπ₀ (projMap (GrouplikeOmegaSpectrum.spB A hA) 1) c) =
      mapπ₀ (mulMap (GrouplikeOmegaSpectrum.spB A hA)) c at hh
  exact (congrArg₂ (GammaSpace.piZeroMul hA) ha hb).symm.trans
    (hh.trans (pMul_spec (GrouplikeOmegaSpectrum.spB A hA) hc).symm)

theorem grouplike_of_units (A : GammaSpace.{u}) (hA : A.IsSpecial)
    (hu : letI := GammaSpace.piZeroCommMonoid A hA
      ∀ a : (A.level 1).π₀, IsUnit a) :
    CoherentGamma.IsGrouplike (GrouplikeOmegaSpectrum.spB A hA) := by
  let := GammaSpace.piZeroCommMonoid A hA
  apply ParametrizedSpectrification.isGrouplike_of_pi0
  intro a
  have h := (hu a).map (componentConvention A hA).toMonoidHom
  exact isUnit_iff_exists_inv.mp h

variable {E : SSet.{u}} (p : E ⟶ CoCart.NFin.{u}) (hm : CoCart.IsSymMonPresentation p)

abbrev coreProjection := InvertiblePresentation.projection p hm
abbrev gamma := PicardGamma.gamma (coreProjection p hm)

theorem special : (gamma p hm).IsSpecial :=
  PicardSpecial.gamma_special (coreProjection p hm)
    (InvertiblePresentation.properties p hm).1 (InvertiblePresentation.properties p hm).2

theorem grouplike : CoherentGamma.IsGrouplike (GrouplikeOmegaSpectrum.spB (gamma p hm) (special p hm)) :=
  grouplike_of_units (gamma p hm) (special p hm)
    (PicardGammaComponents.actual_picard_grouplike p hm)

def spectrum : Spectrum.{u} := Spectrum.qFunctor.obj (nablaFunctor.obj (gamma p hm))

theorem spectrum_omega : (spectrum p hm).IsOmegaSpectrum :=
  OmegaSpectrumReplacement.omega_spectrum_replacement.1 (nablaFunctor.obj (gamma p hm))

theorem spectrum_kan (n : ℕ) : KanComplex (PtSSet.toSSet.obj ((spectrum p hm).E n)) :=
  OmegaSpectrumReplacement.omega_spectrum_replacement.2.1 (nablaFunctor.obj (gamma p hm)) n

theorem nabla_omega : (nablaFunctor.obj (gamma p hm)).IsOmegaSpectrum :=
  GrouplikeOmegaSpectrum.nabla_isOmegaSpectrum_of_grouplike (special p hm) (grouplike p hm)

def zeroUnit : (gamma p hm).level 1 ⟶ PtSSet.toSSet.obj ((spectrum p hm).E 0) :=
  PtSSet.toSSet.map (gamma p hm).nablaZeroIso.inv ≫
    PtSSet.toSSet.map ((Spectrum.qUnitNat.app (nablaFunctor.obj (gamma p hm))).f 0)

theorem zeroUnit_weak : SSetW.IsWeakEquivalence (zeroUnit p hm) :=
  GrouplikeOmegaSpectrum.zeroSpace_qUnit_weak_of_grouplike (special p hm) (grouplike p hm)

def parametrizedUnit : gamma p hm ⟶ ParametrizedSpectrification.GAs (gamma p hm) :=
  ParametrizedSpectrification.unitG (gamma p hm)

theorem parametrizedUnit_weak (S : StableAdams.GammaSpaceHomotopyTheory.FinPt) :
    SSetW.IsWeakEquivalence (PtSSet.toSSet.map ((parametrizedUnit p hm).hom.app S)) :=
  GrouplikeOmegaSpectrum.unitG_weak (gamma p hm) (special p hm) (grouplike p hm) S

def unitFibreToZero :
    (CoCart.fib (coreProjection p hm) (CoCart.vtx 1) : SSet.{u}) ⟶
      PtSSet.toSSet.obj ((spectrum p hm).E 0) :=
  PicardSpecial.fibreIncl (coreProjection p hm) 1 ≫
    (GammaNormalize.quotientMap (PicardGamma.diagram (coreProjection p hm))).app
      (StableAdams.GammaSpaceHomotopyTheory.FinPt.of 1) ≫ zeroUnit p hm

theorem unitFibreToZero_weak : SSetW.IsWeakEquivalence (unitFibreToZero p hm) :=
  (PicardSpecial.fibreIncl_weak (coreProjection p hm)
    (InvertiblePresentation.properties p hm).1 1).comp
      ((PicardGamma.quotient_weak (coreProjection p hm)
        (InvertiblePresentation.properties p hm).1 (InvertiblePresentation.properties p hm).2
        (StableAdams.GammaSpaceHomotopyTheory.FinPt.of 1)).comp (zeroUnit_weak p hm))

def invertibleCoreToZero : InvertibleFiberCore.invertibleCore p hm ⟶
    PtSSet.toSSet.obj ((spectrum p hm).E 0) :=
  (InvertibleFiberCore.unitFibreIso p hm).inv ≫ unitFibreToZero p hm

theorem invertibleCoreToZero_weak : SSetW.IsWeakEquivalence (invertibleCoreToZero p hm) :=
  (SSetW.isWeakEquivalence_of_isIso (InvertibleFiberCore.unitFibreIso p hm).inv).comp
    (unitFibreToZero_weak p hm)

end
end StableAdams.PicardGammaSpace.PicardSpectrum
