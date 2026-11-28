module

public import StableAdams.AlgebraicTopology.Spectra.Sequential.StableHomotopyGroup.Basic
public import StableAdams.AlgebraicTopology.GammaSpace.Spectrification.PreservesWeakEquivalences
public import StableAdams.AlgebraicTopology.Spectra.Sequential.StableHomotopyGroup.StableWeakEquivalence
public import StableAdams.AlgebraicTopology.GammaSpace.Delooping.LevelOneUniverseZero
public import StableAdams.AlgebraicTopology.GammaSpace.Delooping.LevelOne
public import StableAdams.AlgebraicTopology.ModelCategory.BousfieldFriedlander.Stable.TensorInvariance
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Naturality and stable invariance of the unit `u_A`

For special `A` and `G` in the coherent model `SpecialGamma.{u}`, with the actual unit
`u_A = etaSp.app A : A → G_A^s`:

* `etaSp_naturality'`: `f ≫ u_G = u_A ≫ G^s(f)` for every `f : A ⟶ G`;
* **`nabla_unit_stable`**: `∇(u_A)` is a stable weak equivalence of the associated sequential
  spectra.
-/

open CategoryTheory Limits Opposite Simplicial MonoidalCategory HomotopicalAlgebra

universe u

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.GroupCompletionStableEquivalence

open StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.BFGamma StableAdams.GammaSpaceHomotopyTheory.PtSSet StableAdams.GammaSpaceHomotopyTheory.SegalSpectrification
 StableAdams.GammaSpaceHomotopyTheory.SegalSpectrification.CoherentGamma StableAdams.GammaSpaceHomotopyTheory.ParametrizedSpectrification
 StableAdams.GammaSpaceHomotopyTheory.GrouplikeOmegaSpectrum

attribute [local instance] bfModel

/-- Naturality of the unit. -/
theorem etaSp_naturality' {A G : SpecialGamma.{u}} (f : A ⟶ G) :
    f ≫ GroupCompletionFunctor.etaSp.app G = GroupCompletionFunctor.etaSp.app A ≫ GroupCompletionFunctor.Lsp.map f :=
  GroupCompletionFunctor.etaSp.naturality f

/-! ### The associated spectra -/

/-- **`∇(u_A)` is a stable weak equivalence** of sequential spectra, for every special `A`. -/
theorem nabla_unit_stable (A : SpecialGamma.{u}) :
    Spectrum.IsStableWeakEquivalence (nablaFunctor.map (unitG A.obj)) := by
  have h1 : Spectrum.IsStableWeakEquivalence (nablaFunctor.map (shiftNat (unitG A.obj) (FinPt.of 1))) :=
    (levelOne_iff_stable_one A).1 (nabla_unit_level_one A)
  have h := congrArg nablaFunctor.map (DeloopingAssemblyMap.shiftNat_unitG_oneIso A.obj)
  simp only [Functor.map_comp] at h
  have hi : ∀ (B : GammaSpace.{u}), RelativeCategoryHammocks.stableWeakEquivalences (nablaFunctor.map (ComponentMonoidGroupCompletion.oneIso B).hom) :=
    fun B => StablePushoutMayerVietoris.isStableWeak_of_isIso _
  have h2 : RelativeCategoryHammocks.stableWeakEquivalences (nablaFunctor.map (ComponentMonoidGroupCompletion.oneIso A.obj).hom ≫
      nablaFunctor.map (unitG A.obj)) := by
    rw [← h]
    exact (RelativeCategoryHammocks.stableWeakEquivalences.{u}).comp_mem _ _ h1 (hi _)
  exact (RelativeCategoryHammocks.stableWeakEquivalences.{u}).of_precomp _ _ (hi _) h2

end StableAdams.GammaSpaceHomotopyTheory.GroupCompletionStableEquivalence
