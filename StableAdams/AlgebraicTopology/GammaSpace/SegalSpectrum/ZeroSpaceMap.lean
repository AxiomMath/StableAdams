module

public import StableAdams.AlgebraicTopology.GammaSpace.Special.Multiplication
public import StableAdams.AlgebraicTopology.Spectra.Sequential.OmegaSpectrum.Replacement.Functor
public import Mathlib.CategoryTheory.Monoidal.Mon
public import Mathlib.Tactic.Lemma
public import Mathlib.Tactic.TypeStar
public import StableAdams.AlgebraicTopology.GammaSpace.Spectrification.Parametrized
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The natural zero-space map `B(𝟏) → Ω^∞ Q∇B`

`zeroMapQ B` is the zero-space map `B(𝟏) ≅ (∇B)₀ → (Q∇B)₀ = Ω^∞ Q∇B`. It is natural in every map of
Γ-spaces (`zeroMapQ_natural`, from `nablaZeroIso_inv_naturality` and the naturality of `qUnitNat`).
-/

open CategoryTheory Limits
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.SegalSpectrification StableAdams.GammaSpaceHomotopyTheory.SegalSpectrification.CoherentGamma

universe u

noncomputable section

namespace StableAdams.SegalSphereSpectrum

lemma paste_sq {C : Type*} [Category C] {a a' b b' c c' : C} {i : a ⟶ b} {m : b ⟶ b'} {p : a ⟶ a'}
    {i' : a' ⟶ b'} {q : b ⟶ c} {q' : b' ⟶ c'} {r : c ⟶ c'} (h1 : i ≫ m = p ≫ i') (h2 : m ≫ q' = q ≫ r) :
    p ≫ i' ≫ q' = (i ≫ q) ≫ r := by
  rw [← reassoc_of% h1, h2, Category.assoc]

/-- The actual zero-space map `B(𝟏) ≅ (∇B)₀ → (Q∇B)₀ = Ω^∞ Q∇B`. -/
abbrev zeroMapQ (B : GammaSpace.{u}) : B.obj.obj (FinPt.of 1) ⟶ ((nablaFunctor.obj B).qSpectrum).E 0 :=
  B.nablaZeroIso.inv ≫ (Spectrum.qUnitNat.app (nablaFunctor.obj B)).f 0

/-- **The zero-space map `B(𝟏) → Ω^∞ Q∇B` is natural** in every map of Γ-spaces. -/
theorem zeroMapQ_natural {B B' : GammaSpace.{u}} (φ : B ⟶ B') :
    φ.hom.app (FinPt.of 1) ≫ zeroMapQ B' = zeroMapQ B ≫ (Spectrum.qFunctor.map (nablaFunctor.map φ)).f 0 := by
  exact paste_sq (ParametrizedSpectrification.nablaZeroIso_inv_naturality φ)
    (congrArg (fun t => Spectrum.Hom.f t 0) (Spectrum.qUnitNat.naturality (nablaFunctor.map φ)))

end StableAdams.SegalSphereSpectrum
