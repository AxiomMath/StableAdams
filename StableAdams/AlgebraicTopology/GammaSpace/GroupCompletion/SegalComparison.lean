module

public import StableAdams.AlgebraicTopology.GammaSpace.Special.Multiplication
public import StableAdams.AlgebraicTopology.Spectra.Sequential.OmegaSpectrum.Replacement.Functor
public import StableAdams.AlgebraicTopology.GammaSpace.Spectrification.Parametrized
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The Segal group-completion comparison `A(𝟏) → Ω^∞ Q∇A`

* `srcCmp B : B(𝟏) → (Q∇B)₀`, the literal comparison `B(𝟏) ≅ (∇B)₀ → (Q∇B)₀` (the specified unit of `Q`);
* `srcCmp_natural`: it is natural in maps of Γ-spaces.
-/

open CategoryTheory

set_option backward.isDefEq.respectTransparency false

universe u

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.SegalGroupCompletionComparison

open StableAdams.GammaSpaceHomotopyTheory.SegalSpectrification StableAdams.GammaSpaceHomotopyTheory.SegalSpectrification.CoherentGamma StableAdams.GammaSpaceHomotopyTheory.ParametrizedSpectrification

/-- **The literal comparison** `B(𝟏) ≅ (∇B)₀ → (Q∇B)₀`. -/
def srcCmp (B : GammaSpace.{u}) :
    B.obj.obj (FinPt.of 1) ⟶ (Spectrum.qFunctor.obj (nablaFunctor.obj B)).E 0 :=
  B.nablaZeroIso.inv ≫ (Spectrum.qUnitNat.app (nablaFunctor.obj B)).f 0

/-- The literal comparison is natural. -/
theorem srcCmp_natural {B B' : GammaSpace.{u}} (φ : B ⟶ B') :
    φ.hom.app (FinPt.of 1) ≫ srcCmp B' =
      srcCmp B ≫ (Spectrum.qFunctor.map (nablaFunctor.map φ)).f 0 := by
  have h := congrArg (fun t => Spectrum.Hom.f t 0) (Spectrum.qUnitNat.naturality (nablaFunctor.map φ))
  simp only [Functor.id_map, Spectrum.comp_f] at h
  unfold srcCmp
  rw [← Category.assoc, ← nablaZeroIso_inv_naturality φ, Category.assoc, Category.assoc]
  exact congrArg _ h

end StableAdams.GammaSpaceHomotopyTheory.SegalGroupCompletionComparison
