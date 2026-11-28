module

public import StableAdams.AlgebraicTopology.Spectra.Sequential.OmegaSpectrum.Positive.Basic
public import StableAdams.AlgebraicTopology.GammaSpace.Spectrification.Naturality
import StableAdams.AlgebraicTopology.GammaSpace.SegalSpectrum.PositiveOmegaSpectrum
import StableAdams.AlgebraicTopology.Spectra.Sequential.StableHomotopyGroup.Functor
import StableAdams.AlgebraicTopology.GammaSpace.Spectrification.PreservesWeakEquivalences
import StableAdams.AlgebraicTopology.Spectra.Sequential.MayerVietoris.Colimit
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Stable weak equivalences from the positive levels

* `isIso_colimMap_of_from`: a map of `ℕ`-diagrams of abelian groups which is bijective from some
  stage on induces an isomorphism of colimits;
* `isStableWeak_of_levelWeak_pos`: a map of spectra which is weak in every level `n ≥ 1` is a
  stable weak equivalence (no hypothesis on the spectra);
* `isStableWeak_iff_levelWeak_pos`: between positive `Ω`-spectra, stable weak equivalences are
  exactly the maps weak in every level `n ≥ 1` (with `SegalSpectrification.isLevelWeak_pos_of_isStableWeak`);
* `stable_one_iff_pos`: for special `A`, the stable invariance `∇((u_A)_𝟏)` of `One` is equivalent
  to: `∇((u_A)_𝟏)ₙ` is weak for every `n ≥ 1` (both spectra are positive `Ω`-spectra since `A_𝟏`
  and `(G_A^s)_𝟏` are special).
-/

open CategoryTheory Limits

universe u

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.PositiveLevelStableEquivalence

open StableAdams.GammaSpaceHomotopyTheory.SegalSpectrification StableAdams.GammaSpaceHomotopyTheory.SegalSpectrification.CoherentGamma StableAdams.GammaSpaceHomotopyTheory.ParametrizedSpectrification StableAdams.GammaSpaceHomotopyTheory.GroupCompletionFunctor
  StableAdams.GammaSpaceHomotopyTheory.Spectrum

/-- **Eventually bijective maps of `ℕ`-diagrams of abelian groups induce isomorphisms of
colimits.** -/
theorem isIso_colimMap_of_from {F G : ℕ ⥤ AddCommGrpCat.{u}} (α : F ⟶ G) (k₀ : ℕ)
    (hα : ∀ k, k₀ ≤ k → Function.Bijective (α.app k)) : IsIso (colimMap α) := by
  have : PreservesFilteredColimitsOfSize.{0, 0} (forget AddCommGrpCat.{u}) :=
    preservesSmallestFilteredColimits_of_preservesFilteredColimits _
  have hι : ∀ (j : ℕ) (y : F.obj j),
      colimMap α (colimit.ι F j y) = colimit.ι G j (α.app j y) := fun j y =>
    (ConcreteCategory.congr_hom (ι_colimMap α j) y)
  have hw : ∀ (H : ℕ ⥤ AddCommGrpCat.{u}) (j m : ℕ) (h : j ≤ m) (y : H.obj j),
      colimit.ι H m (H.map (homOfLE h) y) = colimit.ι H j y := fun H j m h y => by
    rw [← ConcreteCategory.comp_apply, colimit.w]
  rw [ConcreteCategory.isIso_iff_bijective]
  refine ⟨fun a b hab => ?_, fun x => ?_⟩
  · obtain ⟨i, a', rfl⟩ := Concrete.colimit_exists_rep F a
    obtain ⟨j, b', rfl⟩ := Concrete.colimit_exists_rep F b
    set m := max (max i j) k₀
    have hi : i ≤ m := (le_max_left i j).trans (le_max_left _ k₀)
    have hj : j ≤ m := (le_max_right i j).trans (le_max_left _ k₀)
    rw [← hw F i m hi, ← hw F j m hj] at hab ⊢
    rw [hι, hι] at hab
    obtain ⟨m', f, g, hfg⟩ := Concrete.colimit_exists_of_rep_eq G _ _ hab
    have hfg' : f = g := Subsingleton.elim _ _
    subst hfg'
    have hm' : m ≤ m' := leOfHom f
    have hn1 := ConcreteCategory.congr_hom (α.naturality f) (F.map (homOfLE hi) a')
    have hn2 := ConcreteCategory.congr_hom (α.naturality f) (F.map (homOfLE hj) b')
    simp only [ConcreteCategory.comp_apply] at hn1 hn2
    have heq : F.map f (F.map (homOfLE hi) a') = F.map f (F.map (homOfLE hj) b') :=
      (hα m' ((le_max_right _ k₀).trans hm')).1 (hn1.trans (hfg.trans hn2.symm))
    rw [show f = homOfLE hm' from rfl] at heq
    rw [← hw F m m' hm', heq, hw F m m' hm']
  · obtain ⟨j, y, rfl⟩ := Concrete.colimit_exists_rep G x
    set m := max j k₀
    obtain ⟨z, hz⟩ := (hα m (le_max_right j k₀)).2 (G.map (homOfLE (le_max_left j k₀)) y)
    exact ⟨colimit.ι F m z, by rw [hι, hz, hw]⟩

/-- **A map of spectra which is weak in every level `n ≥ 1` is a stable weak equivalence.** -/
theorem isStableWeak_of_levelWeak_pos {E F : Spectrum.{u}} (f : E ⟶ F)
    (hf : ∀ n, 1 ≤ n → SSetW.IsWeakEquivalence (PtSSet.toSSet.map (f.f n))) :
    IsStableWeakEquivalence f := by
  intro q
  refine isIso_colimMap_of_from (stableDiagramMap f q) 1 fun k hk => ?_
  have hb := bijective_basedHomotopyGroupMap (N := Fin (stableS0 q + k + 2))
    (realMap f (stableN0 q + k)).f (realMap f (stableN0 q + k)).map_pt
    ((hf (stableN0 q + k) (by omega)).2 _ _)
  have : IsIso ((stableDiagramMap f q).app k) := by
    rw [ConcreteCategory.isIso_iff_bijective]
    exact (Additive.ofMul.bijective.comp hb).comp Additive.toMul.bijective
  exact (ConcreteCategory.isIso_iff_bijective _).1 this

/-- **Between positive `Ω`-spectra, stable weak equivalences are the maps weak in all levels
`n ≥ 1`.** -/
theorem isStableWeak_iff_levelWeak_pos {E F : Spectrum.{u}} (hE : IsPositiveOmegaSpectrum E)
    (hF : IsPositiveOmegaSpectrum F) (f : E ⟶ F) :
    IsStableWeakEquivalence f ↔
      ∀ n, 1 ≤ n → SSetW.IsWeakEquivalence (PtSSet.toSSet.map (f.f n)) :=
  ⟨fun h n hn => isLevelWeak_pos_of_isStableWeak hE hF h n hn,
    isStableWeak_of_levelWeak_pos f⟩

/-- **(R4-i) at `𝟏` as a positive-level statement**: for special `A`, `∇((u_A)_𝟏)` is a stable
weak equivalence iff it is weak in every level `n ≥ 1`. -/
theorem stable_one_iff_pos (A : SpecialGamma.{u}) :
    IsStableWeakEquivalence (nablaFunctor.map (shiftNat (unitG A.obj) (FinPt.of 1))) ↔
      ∀ n, 1 ≤ n → SSetW.IsWeakEquivalence (PtSSet.toSSet.map
        ((nablaFunctor.map (shiftNat (unitG A.obj) (FinPt.of 1))).f n)) :=
  isStableWeak_iff_levelWeak_pos
    (nabla_isPositiveOmegaSpectrum _ (shift_isSpecial A.obj A.property (FinPt.of 1)))
    (nabla_isPositiveOmegaSpectrum _ (shift_isSpecial _ (Lsp.obj A).property (FinPt.of 1))) _

end StableAdams.GammaSpaceHomotopyTheory.PositiveLevelStableEquivalence
