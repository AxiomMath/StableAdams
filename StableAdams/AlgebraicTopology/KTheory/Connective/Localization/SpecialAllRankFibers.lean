module

public import StableAdams.AlgebraicTopology.KTheory.Connective.Localization.SegalGroupCompletion
public import StableAdams.AlgebraicTopology.GammaSpace.Special.LevelEquivalenceInvariance
public import StableAdams.AlgebraicTopology.GammaSpace.ComponentwiseLocalization.Collapse
public import StableAdams.AlgebraicTopology.KTheory.Connective.RankPi0
public import StableAdams.AlgebraicTopology.GammaSpace.ComponentwiseLocalization.CollapseWeakEquiv
public import StableAdams.AlgebraicTopology.KTheory.Connective.Localization.RankFiberUniverseZero
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Specialness of the corrected `𝒫_p`-localized source

The source hypothesis `hA` of the recognition criterion `Gen.nabla_stable_of_seqData` for
`φ = kLocVToS (pUFunctor p)`:

* **`kLocVToK_isLevelWeak_pU`**: the collapse `kLocV 𝒫_p ⟶ KLoc 𝒫_p` is a levelwise weak equivalence;
* **`isSpecial_kLocV_pU`**: `locV rankHom 𝒫_p` is special, unconditionally
  (`GammaSpace.isSpecial_iff_of_isLevelWeakEquivalence` with `isSpecial_KLoc_pU`);
* **`isPiZeroBij_kLocRankV_pU`**: the integral rank of the corrected source is bijective on components at every level
  (`isPiZeroBij_kLocRank_pU` for `KLoc`, transported along the collapse by `bijective_mapπ₀`);
* `KLocVS p`, the corrected source as an object of the special model, and **`kLocV_segal p`**: the full
  SegalGroupCompletionComparison group-completion record for it; **`kLocVToKS`**, the collapse as a map of special Γ-spaces.
-/

open CategoryTheory Limits Simplicial StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.MonoidGamma StableAdams.ConnectiveComplexKTheory.KGeom StableAdams.ArithmeticFractureSquare.ModP
 StableAdams.ConnectiveComplexKTheory.HZ StableAdams.GammaSpaceHomotopyTheory.SegalSpectrification StableAdams.GammaSpaceHomotopyTheory.SegalSpectrification.CoherentGamma

noncomputable section

attribute [-instance] CategoryTheory.catToReflQuiver

namespace StableAdams.AlgebraicPermutativeCategories.RankLocal

variable (p : ℕ) [Fact p.Prime]

theorem kLocVToK_isLevelWeak_pU : GammaSpace.IsLevelWeakEquivalence (kLocVToK (pUFunctor p)).hom :=
  fun X => kLocVToK_levelWeak_pU p X

/-- **The corrected `𝒫_p`-localized source is special.** -/
theorem isSpecial_kLocV_pU : (kLocV (pUFunctor p)).IsSpecial :=
  (GammaSpace.isSpecial_iff_of_isLevelWeakEquivalence _ (kLocVToK_isLevelWeak_pU p)).2 (isSpecial_KLoc_pU p)

/-- The corrected source as a special Γ-space. -/
abbrev KLocVS : SpecialGamma.{0} := ⟨kLocV (pUFunctor p), isSpecial_kLocV_pU p⟩

/-- The collapse as a map of special Γ-spaces. -/
abbrev kLocVToKS : KLocVS p ⟶ KLocS p := ObjectProperty.homMk (kLocVToK (pUFunctor p))

/-- **The integral rank of the corrected source is bijective on components at every level.** -/
theorem isPiZeroBij_kLocRankV_pU : IsPiZeroBij (locRankV rankHom (pUFunctor p)) := by
  intro X
  have h1 := isPiZeroBij_kLocRank_pU p (fun X v _ => hasGoodFib_rankHom X v) X
  have h2 := (kLocVToK_levelWeak_pU p X).bijective_mapπ₀
  have e : SSet.mapπ₀ (PtSSet.toSSet.map ((locRankV rankHom (pUFunctor p)).hom.app X)) =
      SSet.mapπ₀ (PtSSet.toSSet.map ((kLocRank (pUFunctor p)).hom.app X)) ∘
        SSet.mapπ₀ (PtSSet.toSSet.map ((kLocVToK (pUFunctor p)).hom.app X)) := by
    funext x
    rw [Function.comp_apply, ← SSet.mapπ₀_comp_apply, ← Functor.map_comp]
    rw [← kLocVToK_rank]
    rfl
  rw [e]
  exact h1.comp h2

end StableAdams.AlgebraicPermutativeCategories.RankLocal
