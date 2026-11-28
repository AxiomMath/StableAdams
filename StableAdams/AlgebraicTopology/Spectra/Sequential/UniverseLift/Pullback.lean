module

public import StableAdams.AlgebraicTopology.Spectra.Sequential.UniverseLift.Basic
import StableAdams.AlgebraicTopology.Spectra.Sequential.OmegaSpectrum.Replacement.PreservesPullback
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Limits StableAdams.GammaSpaceHomotopyTheory StableAdams.ArithmeticFractureSquare.Coherent

namespace StableAdams.ArithmeticFractureSquare.SpectrumUniverseLift

theorem ptSSetUL_isPullback {P A B D : PtSSet.{0}} {pa : P ⟶ A} {pb : P ⟶ B}
    {f : A ⟶ D} {g : B ⟶ D} (h : IsPullback pa pb f g) :
    IsPullback (ptSSetUL.map pa) (ptSSetUL.map pb) (ptSSetUL.map f) (ptSSetUL.map g) := by
  have hw : ptSSetUL.map pa ≫ ptSSetUL.map f = ptSSetUL.map pb ≫ ptSSetUL.map g :=
    (ptSSetUL.map_comp pa f).symm.trans
      ((congrArg (fun k : P ⟶ D => ptSSetUL.map k) h.w).trans (ptSSetUL.map_comp pb g))
  refine PtSSet.isPullback_of_pointwise hw ?_ ?_
  · intro K x y ha hb
    change ULift.up ((pa.app K).toFun x.down) = ULift.up ((pa.app K).toFun y.down) at ha
    change ULift.up ((pb.app K).toFun x.down) = ULift.up ((pb.app K).toFun y.down) at hb
    exact ULift.ext ((PtSSet.isPullback_pointwise h K).1 x.down y.down
      (congrArg ULift.down ha) (congrArg ULift.down hb))
  · intro K a b hab
    change ULift.up ((f.app K).toFun a.down) = ULift.up ((g.app K).toFun b.down) at hab
    obtain ⟨x, ha, hb⟩ := (PtSSet.isPullback_pointwise h K).2 a.down b.down
      (congrArg ULift.down hab)
    refine ⟨ULift.up x, ?_, ?_⟩
    · change ULift.up ((pa.app K).toFun x) = ULift.up a.down
      exact congrArg ULift.up ha
    · change ULift.up ((pb.app K).toFun x) = ULift.up b.down
      exact congrArg ULift.up hb

theorem spectrumUL_isPullback {P A B D : Spectrum.{0}} {pa : P ⟶ A} {pb : P ⟶ B}
    {f : A ⟶ D} {g : B ⟶ D} (h : IsPullback pa pb f g) :
    IsPullback (spectrumUL.map pa) (spectrumUL.map pb) (spectrumUL.map f) (spectrumUL.map g) := by
  have hw : spectrumUL.map pa ≫ spectrumUL.map f = spectrumUL.map pb ≫ spectrumUL.map g :=
    (spectrumUL.map_comp pa f).symm.trans
      ((congrArg (fun k : P ⟶ D => spectrumUL.map k) h.w).trans (spectrumUL.map_comp pb g))
  refine Spectrum.isPullback_of_level hw fun n => ?_
  exact ptSSetUL_isPullback (Spectrum.isPullback_level h n)

end StableAdams.ArithmeticFractureSquare.SpectrumUniverseLift
