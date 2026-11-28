module

public import StableAdams.AlgebraicTopology.Spectra.Symmetric.Cotensor.FreeEndomorphismRestriction
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.Free.Relabel.EnrichedRestriction
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.Spectra.Symmetric.Free.Relabel.WhiskerLeft
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The symmetric-group action on the levels of cotensors

* `adj1_symm_act`: adjuncts of a post-composition with the action of `[F_aK, Z]`;
* **`cot_act`**: under the actual level identification `cotLevelIso a K n : [F_aK, Z]_n ≅ Map_*(K, Z_{a+n})`, the action of `s ∈ Σ_n` on `[F_aK, Z]_n` is post-composition with `Z(id_a ⊕ s)`
  (`RelabelLeft.relabel_whiskerL`, `homEquiv_symm_rl`).
-/

open CategoryTheory MonoidalCategory MonoidalClosed Limits Opposite

noncomputable section

namespace StableAdams.ConnectiveComplexKTheory.SymStab.CotAct

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymSp StableAdams.ConnectiveComplexKTheory.SymStab
open StableAdams.SectionedFibrationClassification.SymSp.ProjLevel StableAdams.SectionedFibrationClassification.SymStab StableAdams.ConnectiveComplexKTheory.SymStab.CotTwist
open StableAdams.ConnectiveComplexKTheory.SymStab.EnrichedRelabel StableAdams.ConnectiveComplexKTheory.SymStab.RelabelLeft

local notation "𝔪" => FiniteBijection.mk

attribute [-instance] CategoryTheory.catToReflQuiver

/-- Adjuncts of a post-composition with the action of `[F_aK, Z]`. -/
lemma adj1_symm_act (a : ℕ) (K : PointedSSet.{0}) (n : ℕ) {Z : SymmetricSpectrum} (T : PointedSSet.{0})
    (s : 𝔪 n ⟶ 𝔪 n) (g : T ⟶ (ihom ((freeSpectrum a).obj K) ⋙ evSpectrum n).obj Z) :
    ((adj1 a K n).homEquiv T Z).symm (g ≫ act s ((ihom ((freeSpectrum a).obj K)).obj Z)) =
      ((freeSpectrum a).obj K ◁ rl s T) ≫ ((adj1 a K n).homEquiv T Z).symm g := by
  rw [adj1, Adjunction.comp_homEquiv, Equiv.symm_trans_apply, Equiv.symm_trans_apply, homEquiv_symm_rl,
    Adjunction.homEquiv_naturality_left_symm]
  rfl

/-- **The symmetric-group action on cotensor levels.** -/
theorem cot_act (a : ℕ) (K : PointedSSet.{0}) (n : ℕ) (Z : SymmetricSpectrum) (s : 𝔪 n ⟶ 𝔪 n) :
    act s ((ihom ((freeSpectrum a).obj K)).obj Z) ≫ (cotLevelIso a K n).hom.app Z =
      (cotLevelIso a K n).hom.app Z ≫ (ihom K).map (act (𝔪 a ◁ s) Z) := by
  apply ((adj2 a K n).homEquiv ((ihom ((freeSpectrum a).obj K) ⋙ evSpectrum n).obj Z) Z).symm.injective
  have L1 := cot_symm_iso a K n _ Z (act s ((ihom ((freeSpectrum a).obj K)).obj Z))
  have L2 := adj1_symm_act a K n (Z := Z) ((ihom ((freeSpectrum a).obj K) ⋙ evSpectrum n).obj Z) s (𝟙 _)
  have L3 := cot_symm_iso a K n ((ihom ((freeSpectrum a).obj K) ⋙ evSpectrum n).obj Z) Z (𝟙 _)
  have L4 := cot_symm_right a K n _ Z ((cotLevelIso a K n).hom.app Z)
  have R1 := cot_symm_right a K n _ Z ((cotLevelIso a K n).hom.app Z ≫ (ihom K).map (act (𝔪 a ◁ s) Z))
  have R2 : ((freeSpectrumAdj (a + n)).homEquiv _ _).symm
      (uncurry ((cotLevelIso a K n).hom.app Z ≫ (ihom K).map (act (𝔪 a ◁ s) Z))) =
      rl (𝔪 a ◁ s) _ ≫ ((freeSpectrumAdj (a + n)).homEquiv _ _).symm (uncurry ((cotLevelIso a K n).hom.app Z)) := by
    rw [uncurry_natural_right, homEquiv_symm_rl]
  refine L1.trans ?_
  refine ((congrArg _ (Category.id_comp _).symm).trans L2).trans ?_
  refine (congrArg (_ ≫ ·) ((L3.symm.trans (congrArg _ (Category.id_comp _))).trans L4)).trans ?_
  refine Eq.trans ?_ (R1.trans (congrArg (_ ≫ ·) R2)).symm
  exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (relabel_whiskerL a s K _))).trans
    (Category.assoc _ _ _)

end StableAdams.ConnectiveComplexKTheory.SymStab.CotAct
