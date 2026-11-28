module

public import StableAdams.AlgebraicTopology.Spectra.Sequential.UniverseLift.Realization
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.Product.FiniteLimits
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Opposite Simplicial Topology StableAdams.GammaSpaceHomotopyTheory
open StableAdams.GammaSpaceHomotopyTheory.RealizationPiZero StableAdams.GammaSpaceHomotopyTheory.MixedVarianceBarComparison.ULiftReal

universe u

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.SpectrumUniverseLift

private theorem realBase_eq_simplex (X : PtSSet.{u}) :
    PtSSet.realBase X =
      simplex (K := PtSSet.toSSet.obj X) ((X.obj (op ⦋0⦌)).point)
        (default : stdSimplex ℝ (Fin 1)) := by
  let v : (Δ[0] : SSet.{u}) _⦋0⦌ := SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌)
  have h : stdSimplexHomeo 0 default = simplex v default := Subsingleton.elim _ _
  unfold PtSSet.realBase
  rw [h, simplex_naturality]
  rfl

theorem spectrumUL_homeo_base (E : Spectrum.{0}) (n : ℕ) :
    spectrumULRealHomeo E n ((spectrumULObj E).rb n) = E.rb n := by
  change spectrumULRealHomeo E n (PtSSet.realBase ((spectrumULObj E).E n)) =
    PtSSet.realBase (E.E n)
  rw [realBase_eq_simplex, realBase_eq_simplex]
  exact realULiftHomeo_simplex (X := PtSSet.toSSet.obj (E.E n)) ((E.E n).obj (op ⦋0⦌)).point
    (default : stdSimplex ℝ (Fin 1))

theorem spectrumUL_homeo_realMap {E F : Spectrum.{0}} (f : E ⟶ F) (n : ℕ)
    (x : |PtSSet.toSSet.obj ((spectrumULObj E).E n)|) :
    spectrumULRealHomeo F n ((Spectrum.realMap (spectrumUL.map f) n).f x) =
      (Spectrum.realMap f n).f (spectrumULRealHomeo E n x) := by
  have h := realULiftIso_naturality.{1, 0} (PtSSet.toSSet.map (f.f n))
  exact congrArg ULift.down (ConcreteCategory.congr_hom h x)

def spectrumUL_levelGroupHom (E : Spectrum.{0}) (n s : ℕ) :
    HomotopyGroup (Fin (s + 2)) (|PtSSet.toSSet.obj ((spectrumULObj E).E n)|)
      ((spectrumULObj E).rb n) →*
    HomotopyGroup (Fin (s + 2)) (|PtSSet.toSSet.obj (E.E n)|) (E.rb n) :=
  basedHomotopyGroupHom (spectrumULRealHomeo E n : C(_, _)) (spectrumUL_homeo_base E n)

theorem spectrumUL_levelGroupHom_bijective (E : Spectrum.{0}) (n s : ℕ) :
    Function.Bijective (spectrumUL_levelGroupHom E n s) := by
  let f : C(|PtSSet.toSSet.obj ((spectrumULObj E).E n)|, |PtSSet.toSSet.obj (E.E n)|) :=
    spectrumULRealHomeo E n
  let x := (spectrumULObj E).rb n
  have h : Function.Bijective (homotopyGroupMap (Fin (s + 2)) f x) :=
    (IsWeakHomotopyEquivalence.of_homeomorph (spectrumULRealHomeo E n)).2 (s + 1) x
  change Function.Bijective (basedHomotopyGroupMap (N := Fin (s + 2))
    f (spectrumUL_homeo_base E n))
  exact bijective_basedHomotopyGroupMap (N := Fin (s + 2)) f (spectrumUL_homeo_base E n) h

theorem spectrumUL_levelGroupHom_susp (E : Spectrum.{0}) (n s : ℕ) :
    (spectrumUL_levelGroupHom E (n + 1) (s + 1)).comp ((spectrumULObj E).suspHom n s) =
      (E.suspHom n s).comp (spectrumUL_levelGroupHom E n s) := by
  ext a
  induction a using Quotient.inductionOn with
  | h p =>
    refine congrArg (Quotient.mk _) (Subtype.ext (ContinuousMap.ext fun y => ?_))
    exact spectrumUL_realStruct E n (p (Fin.init y)) (y (Fin.last (s + 2)))

theorem spectrumUL_levelGroupHom_natural {E F : Spectrum.{0}} (f : E ⟶ F) (n s : ℕ) :
    (spectrumUL_levelGroupHom F n s).comp (Spectrum.levelHom (spectrumUL.map f) n s) =
      (Spectrum.levelHom f n s).comp (spectrumUL_levelGroupHom E n s) := by
  ext a
  induction a using Quotient.inductionOn with
  | h p =>
    refine congrArg (Quotient.mk _) (Subtype.ext (ContinuousMap.ext fun y => ?_))
    exact spectrumUL_homeo_realMap f n (p y)

end StableAdams.ArithmeticFractureSquare.SpectrumUniverseLift
