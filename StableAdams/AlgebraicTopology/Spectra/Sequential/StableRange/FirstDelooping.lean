module

public import StableAdams.AlgebraicTopology.Spectra.Sequential.OmegaSpectrum.Positive.Basic
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Limits StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.Spectrum

universe u

namespace StableAdams.GammaSpaceHomotopyTheory.SegalSpectrification

/-- In nonnegative degree, the stable map of positive Ω-spectra is
bijective exactly when the corresponding homotopy map at level one is. -/
theorem stableHomotopyGroupMap_bijective_iff_firstDelooping {E F : Spectrum.{u}} (f : E ⟶ F)
    (hE : IsPositiveOmegaSpectrum E) (hF : IsPositiveOmegaSpectrum F) (d : ℕ) :
    Function.Bijective (stableHomotopyGroupMap f (d : ℤ)) ↔ Function.Bijective (RelativeCategoryHammocks.lev f 1 (d + 1)) := by
  let q : ℤ := d
  let k := min 2 d
  have level : stableN0 q + k = 2 := by simp only [q, k, stableN0]; omega
  have index : stableS0 q + k = d := by simp only [q, k, stableN0, stableS0]; omega
  have inclusion (G : Spectrum.{u}) (hG : IsPositiveOmegaSpectrum G) :
      Function.Bijective (colimit.ι (G.stableDiagram q) k) := by
    apply bijective_colimit_ι_from
    apply bijective_map_of_succ_from
    intro j hj
    rw [stableDiagram_map_succ]
    have step := bijective_suspMap_pos hG (stableN0 q + j) (stableS0 q + j + 1) (by omega)
    exact (Additive.ofMul.bijective.comp step).comp Additive.toMul.bijective
  have square : ⇑(stableHomotopyGroupMap f q) ∘ ⇑(colimit.ι (E.stableDiagram q) k) =
      ⇑(colimit.ι (F.stableDiagram q) k) ∘ ⇑((stableDiagramMap f q).app k) :=
    funext fun x => ConcreteCategory.congr_hom (ι_colimMap (stableDiagramMap f q) k) x
  calc
    Function.Bijective (stableHomotopyGroupMap f q) ↔
        Function.Bijective (⇑(stableHomotopyGroupMap f q) ∘ ⇑(colimit.ι (E.stableDiagram q) k)) :=
      (Function.Bijective.of_comp_iff _ (inclusion E hE)).symm
    _ ↔ Function.Bijective (⇑(colimit.ι (F.stableDiagram q) k) ∘
        ⇑((stableDiagramMap f q).app k)) := Iff.of_eq (congrArg Function.Bijective square)
    _ ↔ Function.Bijective ((stableDiagramMap f q).app k) :=
      Function.Bijective.of_comp_iff' (inclusion F hF) _
    _ ↔ Function.Bijective (RelativeCategoryHammocks.lev f 2 (d + 2)) := by
      change Function.Bijective
        (Additive.ofMul ∘ RelativeCategoryHammocks.lev f (stableN0 q + k) (stableS0 q + k + 2) ∘ Additive.toMul) ↔ _
      rw [Function.Bijective.of_comp_iff' Additive.ofMul.bijective,
        Function.Bijective.of_comp_iff _ Additive.toMul.bijective, level, index]
    _ ↔ Function.Bijective (RelativeCategoryHammocks.lev f 1 (d + 1)) := by
      rw [← Function.Bijective.of_comp_iff _ (bijective_suspMap_pos hE 1 d le_rfl),
        ← RelativeCategoryHammocks.suspMap_naturality f 1 (d + 1)]
      exact Function.Bijective.of_comp_iff' (bijective_suspMap_pos hF 1 d le_rfl) _

end StableAdams.GammaSpaceHomotopyTheory.SegalSpectrification
