module

public import StableAdams.AlgebraicTopology.KTheory.Connective.Localization.GroupCompletion.SequentialHomologyDegreeZero
import StableAdams.AlgebraicTopology.KTheory.Connective.Localization.RankFiberUniverseZero
import StableAdams.AlgebraicTopology.KTheory.Connective.Localization.Homology.LevelOneUnitIntegral
import StableAdams.AlgebraicTopology.KTheory.Connective.Localization.Homology.PositiveDegreeLocal
import StableAdams.AlgebraicTopology.KTheory.Connective.Localization.GroupCompletion.RankFiberFiniteType
import StableAdams.AlgebraicTopology.KTheory.Connective.Localization.GroupCompletion.Grouplike
import StableAdams.AlgebraicTopology.KTheory.Connective.Localization.GroupCompletion.Pi0
import StableAdams.AlgebraicTopology.KTheory.Connective.Localization.GroupCompletion.SequentialHomologyTransfer
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The actual recognition: `∇(kLocVToS 𝒫_p)` is a stable weak equivalence

* **`seqData_kLocVToS`**: the all-degree integral `SeqData` for `φ = kLocVToS (pUFunctor p)` at the vertex
  `η_K(vMay uContPermCat uLine)`: degree `0` by `seqData_kLocVToS_zero`, degrees `≥ 1` by `seqData_of_loc` from
  `seqData_act_line` along the level-one units, which are integral `SP(p)`-localizations (`sLoc_unitV_pU` with
  `hasGoodFib_rankHom`, `hasGoodFib_sRank`) into `SP(p)`-local homology (`isLocal_H_locV_pU`);
* **`nabla_kLocVToS_stable`**: `Gen.nabla_stable_of_seqData` applies, with `isSpecial_kLocV_pU`,
  `isSpecial_sLocV_pU`, `sLocV_grouplike` and `pi0GroupCompletion_kLocVToS`;
* **`kuLoc_zigzag_sLocV`**: the actual `E = kuLoc 𝒫_p` is joined to `∇(sLocV 𝒫_p)` by the two stable weak
  equivalences `∇(kLocVToK)` and `∇(kLocVToS)`, with the strict rank identities over `ℕ → ℤ`.
-/

open CategoryTheory Opposite Simplicial StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.MonoidGamma StableAdams.GammaSpaceHomotopyTheory.SegalSpectrification
  StableAdams.GammaSpaceHomotopyTheory.SegalSpectrification.CoherentGamma StableAdams.ConnectiveComplexKTheory.KGeom StableAdams.ConnectiveComplexKTheory.KGeom.Virtual.SInv
  StableAdams.ConnectiveComplexKTheory.HomologicalFibre StableAdams.ArithmeticFractureSquare.ModP StableAdams.ConnectiveComplexKTheory.KGeom.Virtual.SInv.RectBar StableAdams.ArithmeticFractureSquare

noncomputable section

attribute [-instance] CategoryTheory.catToReflQuiver

namespace StableAdams.AlgebraicPermutativeCategories.RankLocal

variable (p : ℕ) [Fact p.Prime]

/-- **The all-degree sequential homology datum for the actual corrected comparison.** -/
theorem seqData_kLocVToS (q : ℕ) :
    SeqData (actH _ (isSpecial_kLocV_pU p) (vL p) q).hom
      (actH _ (isSpecial_sLocV_pU p)
        ((PtSSet.toSSet.map ((kLocVToS (pUFunctor p)).hom.app (FinPt.of 1))).app _ (vL p)) q).hom
      (H1 (kLocVToS (pUFunctor p)) q).hom := by
  rcases q with _ | k
  · exact seqData_kLocVToS_zero p
  · exact seqData_of_loc _ _ (seq_hφ p _) (seq_hψ p _) (seq_hu p _) (seq_huφ p _) (ArithmeticFracture.SP p)
      (sLoc_unitV_pU p rankHom (fun w => hasGoodFib_rankHom (FinPt.of 1) w) _)
      (sLoc_unitV_pU p sRank (fun w => hasGoodFib_sRank (FinPt.of 1) w) _)
      (bij_of_isLocal (isLocal_H_locV_pU p rankHom (fun w => hasGoodFib_rankHom (FinPt.of 1) w) k))
      (bij_of_isLocal (isLocal_H_locV_pU p sRank (fun w => hasGoodFib_sRank (FinPt.of 1) w) k))
      (seqData_act_line (k + 1))

/-- **`∇(kLocVToS 𝒫_p)` is a stable weak equivalence** (`Gen.nabla_stable_of_seqData`). -/
theorem nabla_kLocVToS_stable :
    Spectrum.IsStableWeakEquivalence (GammaSpace.nablaMap (kLocVToS (pUFunctor p))) :=
  Gen.nabla_stable_of_seqData (isSpecial_kLocV_pU p) (isSpecial_sLocV_pU p) (sLocV_grouplike p)
    (kLocVToS (pUFunctor p)) (pi0GroupCompletion_kLocVToS p) (vL p) (seqData_kLocVToS p)

/-- **The actual `E = kuLoc 𝒫_p` is stably equivalent to the corrected virtual target `∇(sLocV 𝒫_p)`**, through the
actual zigzag `E ← ∇(kLocV 𝒫_p) → ∇(sLocV 𝒫_p)`, compatibly with the integral ranks. -/
theorem kuLoc_zigzag_sLocV :
    Spectrum.IsStableWeakEquivalence (GammaSpace.nablaMap (kLocVToK (pUFunctor p))) ∧
      Spectrum.IsStableWeakEquivalence (GammaSpace.nablaMap (kLocVToS (pUFunctor p))) ∧
      kLocVToK (pUFunctor p) ≫ kLocRank (pUFunctor p) = locRankV rankHom (pUFunctor p) ∧
      kLocVToS (pUFunctor p) ≫ locRankV sRank (pUFunctor p) = locRankV rankHom (pUFunctor p) ≫ natToInt :=
  ⟨kuLocVToK_stable_pU p, nabla_kLocVToS_stable p, kLocVToK_rank, kLocVToS_rank⟩

end StableAdams.AlgebraicPermutativeCategories.RankLocal
