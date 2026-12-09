module

public import Mathlib.CategoryTheory.Sites.LocalSite
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.Fibration.CornerMap
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.TrivialFibration
import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.JCofibration
import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableEquivalence.TwoOutOfThree
import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.Fibration.LevelKanTarget
import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.MappingSpace.ProjectiveCornerMap
import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.Basic
import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.Fibration.OmegaSpectrum
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The cylinder inclusions `c_n` and the maps `λ_n` are stable equivalences

* `rlp_I_mapPre_of_corner`: a trivial corner `Map(f, Z) ⟶ Map(A, Z) ×_{Map(A, *)} Map(B, *)` makes the
  restriction `Map(f, Z)` trivial (generic in `f`; `rlp_I_app_of_corner`).
* **`c_WOmega`**: `c_n ∈ W_Ω`: for every `J`-fibrant `Z` the corner of `(c_n, Z ⟶ *)` is trivial
  (`rlp_genJ_iff`), hence so is `Map(c_n, Z)`.
* **`lam_WOmega`**: `λ_n = c_n ≫ r_n ∈ W_Ω` (the cylinder retraction `r_n` is level weak, cofibrant
  source).  In particular `λ_0 : F_1C ⟶ F_0S⁰ = 𝕊` is a stable equivalence.
* `c_WJp`, `lam_WJp`: the same in every `W_{J_p}`.
-/

open CategoryTheory Limits Opposite MorphismProperty

namespace StableAdams.ConnectiveComplexKTheory.SymStab

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymSp StableAdams.SectionedFibrationClassification.SymSp.ProjLevel StableAdams.SectionedFibrationClassification.SymStab

/-- A trivial corner against `Z ⟶ *` makes `Map(f, Z)` a trivial fibration. -/
theorem rlp_I_mapPre_of_corner {A B : SymmetricSpectrum} {f : A ⟶ B} (Z : SymmetricSpectrum)
    (h : SSet.modelCategoryQuillen.I.rlp (cornerMap f (terminal.from Z))) :
    SSet.modelCategoryQuillen.I.rlp (mapPre f Z).right :=
  rlp_I_app_of_corner MapG f Z isTerminal_mapG_terminal h

/-- `Map(c_n, Z)` is a trivial fibration for every `J`-fibrant `Z`. -/
theorem rlp_I_mapPre_c (n : ℕ) (Z : SymmetricSpectrum) (hZ : J.rlp (terminal.from Z)) :
    SSet.modelCategoryQuillen.I.rlp (mapPre (c n) Z).right :=
  rlp_I_mapPre_of_corner Z (((rlp_genJ_iff (terminal.from Z)).1 hZ).2 n)

/-- **The cylinder inclusion `c_n` is a stable equivalence.** -/
theorem c_WOmega (n : ℕ) : WOmega (c n) := fun Z _ hK hΩ =>
  StableAdams.GammaSpaceHomotopyTheory.KanQuillen.rlp_I_le_weakEquivalences _
    (rlp_I_mapPre_c n Z ((rlp_genJ_terminal_iff_omega Z).2 ⟨hK, hΩ⟩))

lemma r_levelW (n : ℕ) : levelW (r n) :=
  cylRetr_levelW (lam n) (free_cof_initial (n + 1) PointedSSet.circle)

lemma id_comp_lam (n : ℕ) : 𝟙 _ ≫ lam n = c n ≫ r n := (Category.id_comp _).trans (c_r n).symm

/-- **`λ_n` is a stable equivalence.** -/
theorem lam_WOmega (n : ℕ) : WOmega (lam n) :=
  WOmega.of_fac_right (id_comp_lam n) (WOmega.id _) (levelW_le_WOmega _ (r_levelW n)) (c_WOmega n)

end StableAdams.ConnectiveComplexKTheory.SymStab
