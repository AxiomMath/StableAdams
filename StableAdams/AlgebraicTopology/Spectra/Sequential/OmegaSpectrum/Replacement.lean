module

public import StableAdams.AlgebraicTopology.Spectra.Sequential.OmegaSpectrum.Replacement.Functor
public import StableAdams.AlgebraicTopology.Spectra.Sequential.StableHomotopyGroup.Basic
import StableAdams.AlgebraicTopology.Spectra.Sequential.OmegaSpectrum.Replacement.IsOmegaSpectrum
import StableAdams.AlgebraicTopology.Spectra.Sequential.OmegaSpectrum.Replacement.UnitStableEquivalence
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The `Ω`-spectrum replacement `E → Q E`

* `Q` is a functor on simplicial spectra (`Spectrum.qFunctor`) with levels
  `(Q E)ₙ = colim_i Sing Ωⁱ |E_{n+i}|` (`qFunctor_obj_E`, definitional);
* every `Q E` is an `Ω`-spectrum in the realized sense (`IsOmegaSpectrum`: every adjoint
  `|Q Eₙ| → Ω |Q Eₙ₊₁|` of the realized structure map is a weak homotopy equivalence), with Kan
  levels;
* the natural map `qUnitNat : 𝟭 ⟶ Q` is a stable weak equivalence at every `E` (iso on every
  sequential stable homotopy group `π_q^{seq}`, the Bousfield–Friedlander class
  `IsStableWeakEquivalence`).

No levelwise equivalence `Eₙ → Q Eₙ` is asserted.
-/

open CategoryTheory Limits

universe u

namespace StableAdams.GammaSpaceHomotopyTheory.OmegaSpectrumReplacement

open Spectrum

/-- The unit `E → Q E` is a stable weak equivalence. -/
theorem isStableWeakEquivalence_qUnitHom (E : Spectrum.{u}) :
    IsStableWeakEquivalence E.qUnitHom :=
  fun q => explicit_omega_stable_homotopy_isomorphism E q

/-- The levels of `Q E` are the paper's `colim_i Sing Ωⁱ |E_{n+i}|`. -/
theorem qFunctor_obj_E (E : Spectrum.{u}) (n : ℕ) :
    (qFunctor.obj E).E n = colimit (Functor.ofSequence (E.qTrans n)) := rfl

/-- The functor `Q` takes values in `Ω`-spectra (in
the realized sense) with Kan levels, and the natural map `𝟭 ⟶ Q` is a stable weak equivalence
at every spectrum. -/
theorem omega_spectrum_replacement :
    (∀ E : Spectrum.{u}, (qFunctor.obj E).IsOmegaSpectrum) ∧
      (∀ (E : Spectrum.{u}) (n : ℕ), SSet.KanComplex (PtSSet.toSSet.obj ((qFunctor.obj E).E n))) ∧
      (∀ E : Spectrum.{u}, IsStableWeakEquivalence (qUnitNat.app E)) :=
  ⟨fun E => (explicit_omega_colimit_fibrancy E).2, fun E => (explicit_omega_colimit_fibrancy E).1,
    fun E => isStableWeakEquivalence_qUnitHom E⟩

end StableAdams.GammaSpaceHomotopyTheory.OmegaSpectrumReplacement
