module

public import StableAdams.AlgebraicTopology.KTheory.Connective.Localization.RankPullback.Cospan
public import StableAdams.AlgebraicTopology.FractureSquare.FracturePullback.Basic
import StableAdams.AlgebraicTopology.KTheory.Connective.Localization.RankFiberUniverseZero
import StableAdams.AlgebraicTopology.KTheory.Connective.Localization.RankPullback.Connectivity
import StableAdams.AlgebraicTopology.Spectra.Sequential.StableHomotopyGroup.StableWeakEquivalence
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Cartesianness of the rank square reduces to positive degrees

For every map `a : k ⟶ H R` with `k` connective and `a_*` bijective on `π₀`, any strict rank square
`e ≫ a = rankQ ≫ coefQ c`, and any additive `c`:

* **`isRankCartesian_of_pos`**: the rank square of `kuLoc L` is homotopy cartesian as soon as the
  integral rank `kuLocToHZ L` is bijective on `π₀` and the comparison
  `kuLoc L ⟶ C = k ×ʰ_{H R} Hℤ` is bijective on `π_q` for every `q ≥ 1` (the degrees `q ≤ 0` are
  `rankPbCmp_le_zero`);
* `kuLocToHZ_pU_bij`, **`isRankCartesian_of_pos_pU`**: for `𝒫_p = pUFunctor p` the integral rank is
  bijective on `π₀`, so cartesianness of the rank square of `kuLoc 𝒫_p` is reduced to positive
  degrees.
-/

open CategoryTheory Limits MorphismProperty HomotopicalAlgebra StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.MonoidGamma StableAdams.ConnectiveComplexKTheory.HZ
  StableAdams.ConnectiveComplexKTheory.KGeom StableAdams.GammaSpaceHomotopyTheory.StableDerivedMappingSpace StableAdams.GammaSpaceHomotopyTheory.ProperModelDerivedPullback StableAdams.GammaSpaceHomotopyTheory.SequentialStableModelStructure StableAdams.GammaSpaceHomotopyTheory.StablePushoutMayerVietoris StableAdams.GammaSpaceHomotopyTheory.Spectrum
  StableAdams.ConnectiveComplexKTheory.HZ.Postnikov StableAdams.ArithmeticFractureSquare.ModP

noncomputable section

namespace StableAdams.AlgebraicPermutativeCategories.RankLocal

variable {R : Type} [AddCommGroup R] (c : ℤ →+ R) {k : SpQ.{0}} (a : k ⟶ spQ (HR R))
  (hk : ∀ q < 0, Subsingleton ((k : Spectrum.{0}).stableHomotopyGroup q))
  (ha0 : Function.Bijective (stableHomotopyGroupMap (a : (k : Spectrum.{0}) ⟶ HR R) 0))

include hk ha0 in
/-- **Cartesianness reduces to positive degrees.** -/
theorem isRankCartesian_of_pos {L : SSet.{0} ⥤ SSet.{0}} (e : spQ (kuLoc L) ⟶ k) (w : e ≫ a = rankQ L ≫ coefQ c)
    (hE : Function.Bijective (stableHomotopyGroupMap (kuLocToHZ L) 0))
    (hpos : ∀ q : ℤ, 1 ≤ q → Function.Bijective (stableHomotopyGroupMap (rankPbCmp c a e w : (kuLoc L : Spectrum.{0}) ⟶ _) q)) :
    IsRankCartesian c a e w := by
  refine (isRankCartesian_iff c a e w).2 ((RelativeCategoryHammocks.isStableWeakEquivalence_iff_bijective _).2 fun q => ?_)
  rcases le_or_gt q 0 with hq | hq
  · exact rankPbCmp_le_zero c a e w hk ha0 hE q hq
  · exact hpos q hq

variable (p : ℕ) [Fact p.Prime]

theorem kuLocToHZ_pU_bij : Function.Bijective (stableHomotopyGroupMap (kuLocToHZ (pUFunctor p)) 0) :=
  (ConcreteCategory.isIso_iff_bijective _).1 (isIso_stableHomotopyGroupMap_kuLocToHZ_pU p fun X v _ => hasGoodFib_rankHom X v)

include hk ha0 in
/-- **For `𝒫_p`, cartesianness of the actual rank square reduces to positive degrees.** -/
theorem isRankCartesian_of_pos_pU (e : spQ (kuLoc (pUFunctor p)) ⟶ k)
    (w : e ≫ a = rankQ (pUFunctor p) ≫ coefQ c)
    (hpos : ∀ q : ℤ, 1 ≤ q →
      Function.Bijective (stableHomotopyGroupMap (rankPbCmp c a e w : (kuLoc (pUFunctor p) : Spectrum.{0}) ⟶ _) q)) :
    IsRankCartesian c a e w :=
  isRankCartesian_of_pos c a hk ha0 e w (kuLocToHZ_pU_bij p) hpos

end StableAdams.AlgebraicPermutativeCategories.RankLocal
