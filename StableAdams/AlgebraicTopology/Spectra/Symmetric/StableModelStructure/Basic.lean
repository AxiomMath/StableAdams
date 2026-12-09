module

public import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.Defs
import StableAdams.AlgebraicTopology.Spectra.Sequential.OmegaSpectrum.StableIffLevelEquivalence
import StableAdams.AlgebraicTopology.Spectra.Symmetric.InjectiveLevelModel.MappingSpaceInvariance
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Symmetric stable localizing-map conventions: basic facts

* the mapping-cylinder factorization `λ_n = c_n ≫ r_n`;
* `J = J₀ ∪ {c_n □ ∂_m}`, `J_p = J ∪ {c(F_n d_s) □ ∂_m}` (definitional), `J ≤ J_p`;
* level weak maps lie in `W_Ω` (injective mapping invariance);
* level weak maps induce isomorphisms on `π_q^{seq} U(-)`, and between `Ω`-spectra the converse holds
  (`StableAdams.GammaSpaceHomotopyTheory.RelativeCategoryHammocks.isStableWeakEquivalence_iff_isLevelWeakEquivalence`, with exactly its
  hypotheses: both spectra `Ω`-spectra, no Kan or connectivity hypothesis).
-/

open CategoryTheory Limits Opposite Simplicial MorphismProperty

namespace StableAdams.SectionedFibrationClassification.SymStab

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymSp StableAdams.SectionedFibrationClassification.SymSp.ProjLevel StableAdams.SectionedFibrationClassification.SymSp.Inj

/-- `λ_n = r_n ∘ c_n`. -/
theorem c_r (n : ℕ) : c n ≫ r n = lam n := cylIncl_cylRetr (lam n)

/-- `c_n` is the bottom (`e₀`) inclusion `F_{n+1}C ≅ F_{n+1}C ⊗ S⁰ → F_{n+1}C ⊗ I₊ → Cyl(λ_n)`. -/
theorem c_eq (n : ℕ) :
    c n = (tensorUnitIso _).inv ≫ (spTensor.obj _).map (endpt 0) ≫ pushout.inl _ _ := rfl

theorem J_eq : J = J₀ ⊔ ofHoms arrJc := rfl

theorem Jp_eq (p : ℕ) : Jp p = J ⊔ ofHoms (arrJp p) := rfl

/-- Level weak equivalences lie in `W_Ω`. -/
theorem levelW_le_WOmega : levelW ≤ WOmega := fun _ _ f hf Z hZ _ _ =>
  injLevel_map_invariance Z hZ f hf

theorem levelW_iff_forgetSeq {E F : SymmetricSpectrum} (f : E ⟶ F) :
    levelW f ↔ StableAdams.GammaSpaceHomotopyTheory.Spectrum.IsLevelWeakEquivalence (forgetSeq.map f) := Iff.rfl

/-- Level weak equivalences induce isomorphisms of all naive groups `π_q^{seq} U(-)`. -/
theorem isIso_piSeq_of_levelW {E F : SymmetricSpectrum} {f : E ⟶ F} (hf : levelW f) (q : ℤ) :
    IsIso ((piSeq q).map f) :=
  StableAdams.GammaSpaceHomotopyTheory.Spectrum.isStableWeakEquivalence_of_isLevelWeakEquivalence
    (f := forgetSeq.map f) hf q

/-- Between `Ω`-spectra, a map is a level weak equivalence iff it induces isomorphisms on all
`π_q^{seq} U(-)`. -/
theorem levelW_iff_piSeq_of_isOmegaSpectrum {E F : SymmetricSpectrum} (hE : IsOmegaSpectrum E)
    (hF : IsOmegaSpectrum F) (f : E ⟶ F) :
    levelW f ↔ ∀ q : ℤ, IsIso ((piSeq q).map f) :=
  (StableAdams.GammaSpaceHomotopyTheory.RelativeCategoryHammocks.isStableWeakEquivalence_iff_isLevelWeakEquivalence hE hF
    (forgetSeq.map f)).symm

end StableAdams.SectionedFibrationClassification.SymStab
