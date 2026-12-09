module

public import StableAdams.AlgebraicTopology.GammaSpace.ComponentwiseLocalization.WithRankZeroSpecial
public import StableAdams.AlgebraicTopology.KTheory.GroupCompletion.Localization.ComponentsGroupCompletion
public import StableAdams.AlgebraicTopology.GammaSpace.Special
public import StableAdams.AlgebraicTopology.KTheory.Connective.RankPi0
import StableAdams.AlgebraicTopology.GammaSpace.ComponentwiseLocalization.PiZero
import StableAdams.AlgebraicTopology.KTheory.Connective.Localization.GroupCompletion.RankFiberConnected
import StableAdams.AlgebraicTopology.KTheory.Connective.Localization.GroupCompletion.RankFiberFiniteType
import StableAdams.AlgebraicTopology.KTheory.GroupCompletion.Recognition.Reduction
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The corrected `𝒫_p`-localized virtual target is grouplike, with components `ℤ`

* generic: **`isConnected_of_weak`** (connectedness transfers forward along a weak equivalence);
  **`isGrouplike_of_pi0`**: the canonical `IsGrouplike` from inverses in `GammaSpace.piZeroCommMonoid` (pattern of
  `sSp_grouplike`); **`grouplike_of_pi0_surj`**: a Γ-map of special Γ-spaces surjective on components at
  `𝟏` carries inverses (`pi0One_mul`, `pi0One_one`);
* for the actual `𝒫_p`: **`isPiZeroBij_sLocRankV_pU`** — every rank fibre of `sLocV 𝒫_p`, including rank zero, is
  connected (`facV_weak`, `isConnected_pU` on `hasGoodFib_sRank`), so its integral rank is
  bijective on components at every level; **`bijective_pi0_sUnitV_pU`**: the corrected unit `sGamma ⟶ sLocV 𝒫_p` is
  bijective on components at `𝟏` (strict rank square `locUnitV_rank`);
* **`sLocVS p`** (the corrected target as a special Γ-space) and **`sLocV_grouplike`**: it is grouplike (from
  `sGamma_grouplike`).
-/

open CategoryTheory Opposite Simplicial StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.MonoidGamma StableAdams.GammaSpaceHomotopyTheory.SegalSpectrification
  StableAdams.GammaSpaceHomotopyTheory.SegalSpectrification.CoherentGamma StableAdams.ConnectiveComplexKTheory.KGeom StableAdams.ConnectiveComplexKTheory.KGeom.Virtual.SInv
  StableAdams.ConnectiveComplexKTheory.HZ StableAdams.ArithmeticFractureSquare.ModP StableAdams.ArithmeticFractureSquare.SimplicialModel

noncomputable section

attribute [-instance] CategoryTheory.catToReflQuiver

namespace StableAdams.AlgebraicPermutativeCategories.RankLocal

/-- Connectedness transfers forward along a weak equivalence. -/
theorem isConnected_of_weak {F G : SSet.{0}} (f : F ⟶ G) (hf : SSetW.IsWeakEquivalence f) [F.IsConnected] :
    G.IsConnected := by
  have hb := hf.bijective_mapπ₀
  obtain ⟨hs, ⟨x⟩⟩ := (SSet.isConnected_iff F).1 inferInstance
  refine (SSet.isConnected_iff G).2 ⟨⟨fun a b => ?_⟩, ⟨f.app _ x⟩⟩
  obtain ⟨a, rfl⟩ := hb.2 a
  obtain ⟨b, rfl⟩ := hb.2 b
  rw [Subsingleton.elim a b]

/-- The canonical grouplikeness from inverses in the component monoid. -/
theorem isGrouplike_of_pi0 (A : SpecialGamma.{0})
    (h : letI := A.obj.piZeroCommMonoid A.property; ∀ a : (A.obj.level 1).π₀, ∃ b, a * b = 1) : IsGrouplike A := by
  rw [isGrouplike_iff]
  intro a
  obtain ⟨b, hb⟩ := h (piZeroEquiv A a)
  refine ⟨(piZeroEquiv A).symm b, (piZeroEquiv A).injective ?_⟩
  rw [piZeroEquiv_mul, Equiv.apply_symm_apply]
  change pMul A _ _ = (piZeroEquiv A) ((piZeroEquiv A).symm (SSet.π₀.mk (basepoint A)))
  rw [Equiv.apply_symm_apply, pMul_eq_piZeroMul]
  exact hb

/-- **A component-surjective Γ-map of special Γ-spaces carries inverses.** -/
theorem grouplike_of_pi0_surj {B B' : GammaSpace.{0}} (hB : B.IsSpecial) (hB' : B'.IsSpecial) (φ : B ⟶ B')
    (hs : Function.Surjective (pi0One φ))
    (h : letI := B.piZeroCommMonoid hB; ∀ a : (B.level 1).π₀, ∃ b, a * b = 1) :
    letI := B'.piZeroCommMonoid hB'; ∀ a : (B'.level 1).π₀, ∃ b, a * b = 1 := by
  let _ := B.piZeroCommMonoid hB
  let _ := B'.piZeroCommMonoid hB'
  intro a
  obtain ⟨c, rfl⟩ := hs a
  obtain ⟨d, hd⟩ := h c
  refine ⟨pi0One φ d, ?_⟩
  rw [← pi0One_mul hB hB' φ, hd, pi0One_one hB hB' φ]

variable (p : ℕ) [Fact p.Prime]

/-- **Every rank fibre of the corrected `sLocV 𝒫_p` is connected; its rank is bijective on components.** -/
theorem isPiZeroBij_sLocRankV_pU : IsPiZeroBij (locRankV sRank (pUFunctor p)) := fun X =>
  (bijective_iff_fib_connected _ X).2 fun w => by
    have := isConnected_pU p _ (hasGoodFib_sRank X w)
    exact isConnected_of_weak _ (facV_weak sRank (pUFunctor p) X (contractible_pU_ptS p) w)

/-- **The corrected unit `sGamma ⟶ sLocV 𝒫_p` is bijective on components at `𝟏`.** -/
theorem bijective_pi0_sUnitV_pU : Function.Bijective (pi0One (locUnitV sRank (varthetaNat p))) := by
  have h1 := isPiZeroBij_sLocRankV_pU p (FinPt.of 1)
  have h2 := isPiZeroBij_sRank (FinPt.of 1)
  have e : SSet.mapπ₀ (PtSSet.toSSet.map ((locRankV sRank (pUFunctor p)).hom.app (FinPt.of 1))) ∘
      pi0One (locUnitV sRank (varthetaNat p)) = SSet.mapπ₀ (PtSSet.toSSet.map (sRank.hom.app (FinPt.of 1))) := by
    funext a
    rw [Function.comp_apply, pi0One, ← SSet.mapπ₀_comp_apply, ← Functor.map_comp]
    exact congrArg (fun φ : sGamma ⟶ gammaSpace ℤ => SSet.mapπ₀ (PtSSet.toSSet.map (φ.hom.app (FinPt.of 1))) a)
      (locUnitV_rank sRank (varthetaNat p))
  rw [← e] at h2
  exact (Function.Bijective.of_comp_iff' h1 _).1 h2

/-- The corrected target as a special Γ-space. -/
abbrev sLocVS : SpecialGamma.{0} := ⟨sLocV (pUFunctor p), isSpecial_sLocV_pU p⟩

/-- **The corrected `𝒫_p`-localized virtual target is grouplike.** -/
theorem sLocV_grouplike : IsGrouplike (sLocVS p) :=
  isGrouplike_of_pi0 _ (grouplike_of_pi0_surj sGamma_isSpecial (isSpecial_sLocV_pU p) _
    (bijective_pi0_sUnitV_pU p).2 sGamma_grouplike)

end StableAdams.AlgebraicPermutativeCategories.RankLocal
