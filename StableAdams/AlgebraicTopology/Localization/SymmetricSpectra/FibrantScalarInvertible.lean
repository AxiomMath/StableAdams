module

public import Mathlib.CategoryTheory.Sites.LocalSite
public import StableAdams.AlgebraicTopology.Localization.SymmetricSpectra.ScalarCriterion.EvaluationLoop
public import StableAdams.AlgebraicTopology.Spectra.Sequential.StableHomotopyGroup.StageMap
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.Defs
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.Localization.SymmetricSpectra.FibrantDegreeMapLocal
import StableAdams.AlgebraicTopology.Localization.SymmetricSpectra.ScalarCriterion.AllDegrees
import StableAdams.AlgebraicTopology.Localization.SymmetricSpectra.ScalarCriterion.StableHomotopyGroup
import StableAdams.AlgebraicTopology.Spectra.Sequential.StableHomotopyGroup.DegreeCast
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# `J_p`-fibrant spectra are the `Ω`-spectra on whose stable groups prime-to-`p` integers act invertibly

* `exists_orderedDegree_level`: every integer `q` is `(k+2) - (n+1)` for some `n, k`;
* **`rlp_genJp_terminal_iff_smul`**: a symmetric spectrum `Z` is `J_p`-fibrant iff it is a level-Kan
  `Ω`-spectrum and, for every `s > 0` prime to `p` and every `q : ℤ`, multiplication by `s` is bijective
  on the ordered stable group `π_q(U Z)` (`StableAdams.LevelToStableHomotopyGroup` convention).

Proof: the `J_p`-fibrant characterization `rlp_genJp_terminal_iff_local` (level-Kan `Ω` and every
`Map(F_n d_s, Z)` weak), the enriched free adjunction `mapPre_freeMap_weak_iff` (level form
`|Map_*(d_s, Z_n)|`), and `dPoly_pre_weak_iff` (all components, all degrees `≥ 1 - n`); every
integer degree is reached at a suitable level via `degreeEquiv`.
-/

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite Simplicial

namespace StableAdams.ConnectiveComplexKTheory.SymStab

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymSp StableAdams.SectionedFibrationClassification.SymSp.ProjLevel StableAdams.SectionedFibrationClassification.SymStab
open StableAdams.GammaSpaceHomotopyTheory StableAdams.LevelToStableHomotopyGroup

noncomputable section

attribute [-instance] CategoryTheory.catToReflQuiver

/-- Every integer degree is an ordered degree `(k+2) - (n+1)`. -/
lemma exists_orderedDegree_level (q : ℤ) : ∃ n k : ℕ, orderedDegree (n + 1) (k + 2) = q :=
  ⟨(1 - q).toNat, (q + (1 - q).toNat - 1).toNat, by simp [orderedDegree]; omega⟩

/-- `|Map_*(d_s, Z_n)|` is weak for every `n` iff multiplication by `s` is bijective on every
ordered stable group of `U Z`. -/
theorem forall_dPoly_pre_weak_iff (s : ℕ) (hs : 0 < s) {Z : SymmetricSpectrum} (hK : IsLevelKan Z)
    (hΩ : IsOmegaSpectrum Z) :
    (∀ n : ℕ, IsWeakHomotopyEquivalence (preC (dPoly s hs) ((evSpectrum n).obj Z))) ↔
      ∀ q : ℤ, Function.Bijective
        (fun x : (forgetSeq.obj Z).stableHomotopyGroup q => s • x) := by
  constructor
  · intro h q
    obtain ⟨n, k, hq⟩ := exists_orderedDegree_level q
    exact (smul_bijective_iff (degreeEquiv (forgetSeq.obj Z) hq) s).1
      ((dPoly_pre_weak_iff n s hs hK hΩ).1 (h n) k)
  · intro h n
    exact (dPoly_pre_weak_iff n s hs hK hΩ).2 fun k => h _

/-- **`J_p`-fibrant spectra**: `Z` is `J_p`-fibrant iff it is a level-Kan `Ω`-spectrum on whose ordered
stable groups `π_q(U Z)` multiplication by every `s > 0` prime to `p` is bijective. -/
theorem rlp_genJp_terminal_iff_smul (p : ℕ) (Z : SymmetricSpectrum) :
    (Jp p).rlp (terminal.from Z) ↔ (IsLevelKan Z ∧ IsOmegaSpectrum Z) ∧
      ∀ (s : {s : ℕ // 0 < s ∧ Nat.Coprime s p}) (q : ℤ), Function.Bijective
        (fun x : (forgetSeq.obj Z).stableHomotopyGroup q => s.1 • x) := by
  rw [rlp_genJp_terminal_iff_local]
  refine and_congr_right fun ⟨hK, hΩ⟩ => ?_
  rw [forall_comm]
  refine forall_congr' fun s => ?_
  rw [← forall_dPoly_pre_weak_iff s.1 s.2.1 hK hΩ]
  exact forall_congr' fun n => mapPre_freeMap_weak_iff (dPoly s.1 s.2.1) Z n

end

end StableAdams.ConnectiveComplexKTheory.SymStab
