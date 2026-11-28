module

public import StableAdams.AlgebraicTopology.GammaSpace.SegalSpectrum.LevelOneBar
public import StableAdams.AlgebraicTopology.Spectra.Sequential.OmegaSpectrum.Replacement.Functor
public import StableAdams.AlgebraicTopology.Spectra.Sequential.StableHomotopyGroup.Basic
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.Spectra.Sequential.StableHomotopyGroup.Functor
import StableAdams.AlgebraicTopology.Spectra.Sequential.OmegaSpectrum.StableIffLevelEquivalence
import StableAdams.AlgebraicTopology.Spectra.Sequential.OmegaSpectrum.Replacement.IsOmegaSpectrum
import StableAdams.AlgebraicTopology.Spectra.Sequential.OmegaSpectrum.Replacement
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The actual `Q` detects stable weakness and is homotopy idempotent

For the actual functor
`Q = Spectrum.qFunctor` and its specified unit `η = Spectrum.qUnitNat` (`η_E = E.qUnitHom`):

* `f` is stable weak iff `Q f` is level weak (`isStableWeak_iff_isLevelWeak_qMap`);
* `Q` preserves level weak equivalences (`isLevelWeak_qMap_of_isLevelWeak`);
* both iterated units `η_{Q E}` and `Q η_E` are level weak (`isLevelWeak_qUnit_qObj`,
  `isLevelWeak_qMap_qUnit`);
* for an `Ω`-spectrum `E`, `η_E` is level weak (`isLevelWeak_qUnit_of_isOmegaSpectrum`).

No equality or monad coherence between the two iterated units is asserted.

Proof: the naturality square of `η`, two-out-of-three for stable weak maps,
stability of the unit (`OmegaSpectrumReplacement.isStableWeakEquivalence_qUnitHom`), `Ω`-fibrancy of `Q E`
(`OmegaSpectrumReplacement.explicit_omega_colimit_fibrancy`) and detection between `Ω`-spectra
(`RelativeCategoryHammocks.isStableWeakEquivalence_iff_isLevelWeakEquivalence`).
-/

open CategoryTheory

universe u

namespace StableAdams.GammaSpaceHomotopyTheory.TwoSidedGrothendieckInvariance

open Spectrum

variable {E F : Spectrum.{u}}

/-- The naturality square of the specified unit. -/
lemma qUnitHom_naturality (f : E ⟶ F) : f ≫ F.qUnitHom = E.qUnitHom ≫ qFunctor.map f :=
  qUnitNat.naturality f

/-- `f` is stable weak iff `Q f` is stable weak (two-out-of-three on the unit square). -/
theorem isStableWeak_iff_isStableWeak_qMap (f : E ⟶ F) :
    IsStableWeakEquivalence f ↔ IsStableWeakEquivalence (qFunctor.map f) := by
  have hE := OmegaSpectrumReplacement.isStableWeakEquivalence_qUnitHom E
  have hF := OmegaSpectrumReplacement.isStableWeakEquivalence_qUnitHom F
  constructor
  · intro hf
    have h : IsStableWeakEquivalence (E.qUnitHom ≫ qFunctor.map f) := by
      rw [← qUnitHom_naturality]; exact hf.comp hF
    exact IsStableWeakEquivalence.of_comp_right hE h
  · intro hq
    have h : IsStableWeakEquivalence (f ≫ F.qUnitHom) := by
      rw [qUnitHom_naturality]; exact hE.comp hq
    exact IsStableWeakEquivalence.of_comp_left hF h

/-- **Detection**: `f` is stable weak iff `Q f` is level weak. -/
theorem isStableWeak_iff_isLevelWeak_qMap (f : E ⟶ F) :
    IsStableWeakEquivalence f ↔ IsLevelWeakEquivalence (qFunctor.map f) :=
  (isStableWeak_iff_isStableWeak_qMap f).trans
    (RelativeCategoryHammocks.isStableWeakEquivalence_iff_isLevelWeakEquivalence
      (OmegaSpectrumReplacement.explicit_omega_colimit_fibrancy E).2 (OmegaSpectrumReplacement.explicit_omega_colimit_fibrancy F).2 _)

/-- **`Q` preserves level weak equivalences.** -/
theorem isLevelWeak_qMap_of_isLevelWeak {f : E ⟶ F} (hf : IsLevelWeakEquivalence f) :
    IsLevelWeakEquivalence (qFunctor.map f) :=
  (isStableWeak_iff_isLevelWeak_qMap f).1 (isStableWeakEquivalence_of_isLevelWeakEquivalence hf)

/-- **For an `Ω`-spectrum `E`, the unit `η_E` is level weak.** -/
theorem isLevelWeak_qUnit_of_isOmegaSpectrum (hE : E.IsOmegaSpectrum) :
    IsLevelWeakEquivalence (qUnitNat.app E) :=
  (RelativeCategoryHammocks.isStableWeakEquivalence_iff_isLevelWeakEquivalence hE
    (OmegaSpectrumReplacement.explicit_omega_colimit_fibrancy E).2 _).1 (OmegaSpectrumReplacement.isStableWeakEquivalence_qUnitHom E)

/-- **The unit `η_{Q E} : Q E → Q Q E` is level weak.** -/
theorem isLevelWeak_qUnit_qObj (E : Spectrum.{u}) :
    IsLevelWeakEquivalence (qUnitNat.app (qFunctor.obj E)) :=
  isLevelWeak_qUnit_of_isOmegaSpectrum (OmegaSpectrumReplacement.explicit_omega_colimit_fibrancy E).2

/-- **The map `Q η_E : Q E → Q Q E` is level weak.** -/
theorem isLevelWeak_qMap_qUnit (E : Spectrum.{u}) :
    IsLevelWeakEquivalence (qFunctor.map (qUnitNat.app E)) :=
  (isStableWeak_iff_isLevelWeak_qMap _).1 (OmegaSpectrumReplacement.isStableWeakEquivalence_qUnitHom E)

end StableAdams.GammaSpaceHomotopyTheory.TwoSidedGrothendieckInvariance
