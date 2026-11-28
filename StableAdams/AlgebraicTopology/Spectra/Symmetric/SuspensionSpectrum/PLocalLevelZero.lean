module

public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.PicardMap.LocalSphereInvertible
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.SequentialComparison.LeftAdjoint
import StableAdams.AlgebraicTopology.Localization.Sphere.Spectrum.RepresentabilityAdditive
import StableAdams.AlgebraicTopology.Localization.SymmetricSpectra.FibrantScalarInvertible
import StableAdams.AlgebraicTopology.Spectra.Sequential.StableHomotopyGroup.LevelToStableMulEquiv
import StableAdams.AlgebraicTopology.Localization.Sphere.SmallModel.SimplicialUnitLocalization
import StableAdams.Tactic.Extensions

@[expose] public section
open CategoryTheory StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.Spectrum StableAdams.GammaSpaceHomotopyTheory.OmegaSpectrumReplacement
open StableAdams.SmashingLocalization StableAdams.ConnectiveComplexKTheory.SymStab StableAdams.SectionedFibrationClassification.SymSp StableAdams.SectionedFibrationClassification.SymStab
open StableAdams.ArithmeticFractureSquare StableAdams.ArithmeticFractureSquare.SphereDegree StableAdams.SectionedFibrationClassification.CBar StableAdams.LevelToStableHomotopyGroup
open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra
noncomputable section
namespace StableAdams.EvenPicardSpectrum.MayRectification
variable (p : ℕ) [Fact p.Prime]

theorem originalPositiveCentralSource_localHigh (m : ℕ) :
    IsSLocalHigh (LocalizationCalculus.Spos p)
      (rp (PtTop.sing (commonRealPointed (singularLocalTwoSphere p) m))).pt := by
  intro s hs n
  let f := rmap (originalPositiveIntegralSimplicialUnit p m)
  let g := (HomotopyGroup.mapHom (N := Fin (n+2)) f.f f.map_pt).toAdditive.toIntLinearMap
  have h : IsLocalizedModule (PLocal.P p).primeCompl g :=
    originalPositiveIntegralSimplicialUnit_localization p m n
  let a : (PLocal.P p).primeCompl := ⟨s,LocalizationCalculus.Spos_le_primeCompl p hs⟩
  exact (Module.End.isUnit_iff _).mp (IsLocalizedModule.map_units g a)

theorem centralLevelZero_localHigh (E : SymmetricSpectrum) :
    IsSLocalHigh (LocalizationCalculus.Spos p) (rp ((Rlev 0).obj (StableAdams.SmashingLocalization.Lc p E))).pt := by
  intro s hs n
  obtain ⟨t,rfl⟩ := Int.eq_ofNat_of_zero_le hs.1.le
  have ht : 0 < t := by exact_mod_cast hs.1
  have hp : Nat.Coprime t p := by
    apply Nat.Coprime.symm
    apply (Fact.out : p.Prime).coprime_iff_not_dvd.mpr
    intro hh
    exact hs.2 (by exact_mod_cast hh)
  let Z := StableAdams.SmashingLocalization.Lc p E
  have h := (rlp_genJp_terminal_iff_smul p Z).1 (central_unit_reflection p E).2.2.1
  let e := positiveOrderedEquiv (E := forgetSeq.obj Z) h.1.2 0 (n+1)
  have hb := h.2 ⟨t,ht,hp⟩ (orderedDegree 0 (n+2))
  have hc := e.symm.bijective.comp (hb.comp e.bijective)
  refine (congrArg Function.Bijective (funext (fun x => ?_))).mpr hc
  change x ^ (t : ℤ) = e.symm ((e x) ^ t)
  rw [zpow_natCast]
  exact e.symm_apply_eq.mpr (map_pow e x t).symm |>.symm

end StableAdams.EvenPicardSpectrum.MayRectification
