module

public import StableAdams.AlgebraicTopology.GammaSpace.GroupCompletion.UniverseZero.Recognition
public import StableAdams.AlgebraicTopology.KTheory.Connective.Localization.SpecialAllRankFibers
public import StableAdams.AlgebraicTopology.GammaSpace.ComponentwiseLocalization.WithRankZeroSpecial
public import StableAdams.AlgebraicTopology.KTheory.GroupCompletion.Localization.ComponentsGroupCompletion
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.KTheory.Connective.Localization.GroupCompletion.Grouplike
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The component group-completion hypothesis for the actual corrected comparison `kLocVToS 𝒫_p`

The `Pi0GroupCompletion` input of `Gen.nabla_stable_of_seqData` for `φ = kLocVToS (pUFunctor p)`,
transported from `unitPi0Can_groupCompletion` along the strict unit square `kLocVToS_unit`
(`unitΓ ≫ η_s = η_K ≫ kLocVToS`), whose two vertical units are bijective on components:

* **`bijective_pi0_kUnitV_pU`**: the corrected source unit `KGeom ⟶ kLocV 𝒫_p` (`isPiZeroBij_rankHom`,
  `isPiZeroBij_kLocRankV_pU`, strict `locUnitV_rank`);
* `bijective_pi0_sUnitV_pU` for the target unit;
* **`pi0GroupCompletion_kLocVToS`**: `Pi0GroupCompletion (isSpecial_kLocV_pU p) (isSpecial_sLocV_pU p)
  (kLocVToS (pUFunctor p))`.
-/

open CategoryTheory Opposite Simplicial StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.MonoidGamma StableAdams.GammaSpaceHomotopyTheory.SegalSpectrification
  StableAdams.GammaSpaceHomotopyTheory.SegalSpectrification.CoherentGamma StableAdams.ConnectiveComplexKTheory.KGeom StableAdams.ConnectiveComplexKTheory.KGeom.Virtual.SInv
  StableAdams.ConnectiveComplexKTheory.KGeom.Virtual.SInv.Pi1Gen StableAdams.ConnectiveComplexKTheory.HZ StableAdams.ArithmeticFractureSquare.ModP StableAdams.GammaSpaceHomotopyTheory.SpectrificationSegalCondition

noncomputable section

attribute [-instance] CategoryTheory.catToReflQuiver

namespace StableAdams.AlgebraicPermutativeCategories.RankLocal

variable (p : ℕ) [Fact p.Prime]

/-- **The corrected source unit is bijective on components at `𝟏`.** -/
theorem bijective_pi0_kUnitV_pU : Function.Bijective (pi0One (locUnitV rankHom (varthetaNat p))) := by
  have h1 := isPiZeroBij_kLocRankV_pU p (FinPt.of 1)
  have h2 := isPiZeroBij_rankHom (FinPt.of 1)
  have e : SSet.mapπ₀ (PtSSet.toSSet.map ((locRankV rankHom (pUFunctor p)).hom.app (FinPt.of 1))) ∘
      pi0One (locUnitV rankHom (varthetaNat p)) = SSet.mapπ₀ (PtSSet.toSSet.map (rankHom.hom.app (FinPt.of 1))) := by
    funext a
    rw [Function.comp_apply, pi0One, ← SSet.mapπ₀_comp_apply, ← Functor.map_comp]
    exact congrArg (fun φ : KGeom ⟶ gammaSpace ℕ => SSet.mapπ₀ (PtSSet.toSSet.map (φ.hom.app (FinPt.of 1))) a)
      (locUnitV_rank rankHom (varthetaNat p))
  rw [← e] at h2
  exact (Function.Bijective.of_comp_iff' h1 _).1 h2

lemma pi0One_comp {A B C : GammaSpace.{0}} (f : A ⟶ B) (g : B ⟶ C) (a : (A.level 1).π₀) :
    pi0One (f ≫ g) a = pi0One g (pi0One f a) := by
  unfold pi0One
  rw [← SSet.mapπ₀_comp_apply, ← Functor.map_comp]
  rfl

lemma pi0_square (a : (KGeom.level 1).π₀) :
    pi0One (locUnitV sRank (varthetaNat p)) (pi0One unitΓ a) =
      pi0One (kLocVToS (pUFunctor p)) (pi0One (locUnitV rankHom (varthetaNat p)) a) := by
  rw [← pi0One_comp, ← pi0One_comp, kLocVToS_unit]

/-- **The component group-completion hypothesis for the actual corrected comparison.** -/
theorem pi0GroupCompletion_kLocVToS :
    Gen.Pi0GroupCompletion (isSpecial_kLocV_pU p) (isSpecial_sLocV_pU p) (kLocVToS (pUFunctor p)) := by
  intro G _ f
  have hK := bijective_pi0_kUnitV_pU p
  have hS := bijective_pi0_sUnitV_pU p
  let uK : (lev (srcSp KGeom KGeom_isSpecial) 1).π₀ →* (lev (srcSp (kLocV (pUFunctor p)) (isSpecial_kLocV_pU p)) 1).π₀ :=
    pi0Can KGeom_isSpecial (isSpecial_kLocV_pU p) (locUnitV rankHom (varthetaNat p))
  let uS : (lev (srcSp sGamma sGamma_isSpecial) 1).π₀ →* (lev (srcSp (sLocV (pUFunctor p)) (isSpecial_sLocV_pU p)) 1).π₀ :=
    pi0Can sGamma_isSpecial (isSpecial_sLocV_pU p) (locUnitV sRank (varthetaNat p))
  let eS : (lev (srcSp sGamma sGamma_isSpecial) 1).π₀ ≃*
      (lev (srcSp (sLocV (pUFunctor p)) (isSpecial_sLocV_pU p)) 1).π₀ := MulEquiv.ofBijective uS hS
  have sq : ∀ a, uS (pi0Can KGeom_isSpecial sGamma_isSpecial unitΓ a) =
      pi0Can (isSpecial_kLocV_pU p) (isSpecial_sLocV_pU p) (kLocVToS (pUFunctor p)) (uK a) := pi0_square p
  obtain ⟨g', hg', uq⟩ := unitPi0Can_groupCompletion G (f.comp uK)
  refine ⟨g'.comp eS.symm.toMonoidHom, ?_, fun g₂ hg₂ => ?_⟩
  · refine DFunLike.ext _ _ fun b => ?_
    obtain ⟨a, rfl⟩ := hK.2 b
    have h := congrArg (fun F => F a) hg'
    change g' (eS.symm (pi0Can _ _ (kLocVToS (pUFunctor p)) (uK a))) = f (uK a)
    rw [← sq a]
    change g' (eS.symm (eS (pi0Can KGeom_isSpecial sGamma_isSpecial unitΓ a))) = _
    rw [MulEquiv.symm_apply_apply]
    exact h
  · have h2 : g₂.comp uS = g' := uq _ (DFunLike.ext _ _ fun a => by
      have h := congrArg (fun F => F (uK a)) hg₂
      change g₂ (uS (pi0Can KGeom_isSpecial sGamma_isSpecial unitΓ a)) = f (uK a)
      rw [sq a]
      exact h)
    refine DFunLike.ext _ _ fun b => ?_
    obtain ⟨c, hc⟩ := hS.2 b
    let c' : (lev (srcSp sGamma sGamma_isSpecial) 1).π₀ := c
    have hb : eS c' = b := hc
    subst hb
    change g₂ (eS c') = g' (eS.symm (eS c'))
    rw [MulEquiv.symm_apply_apply, ← h2]
    rfl

end StableAdams.AlgebraicPermutativeCategories.RankLocal
