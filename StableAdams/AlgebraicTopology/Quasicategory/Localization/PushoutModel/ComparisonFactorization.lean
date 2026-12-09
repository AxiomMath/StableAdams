module

public import StableAdams.AlgebraicTopology.Quasicategory.Localization.PushoutModel.NerveMarkingAdjunct
import StableAdams.AlgebraicTopology.Quasicategory.Localization.PushoutModel.NerveMarkingHom
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Strict (c) reduced to the cell-completion statement for `γ_N`

With `M = markN X W` (`𝔖 N W ⊆ 𝔖 N C`):

* **`sigmaN_weak`** (unconditional): `σ_N = S(σ) : S(𝔖 N C, 𝔖 N W) ⥤ S(C, W)` is homwise weak;
* `gammaN = γ_M : 𝔖 K_W ⥤ S(𝔖 N C, 𝔖 N W)`, the strict adjunct of the comparison that is
  `η ≫ N_hc ℓ` on `N C` and the strict inverse of `ℓ_0⟨w⟩` on each `J`;
* **`gammaN_sigmaN`**: `γ_N ⋙ σ_N` is exactly the strict adjunct of `κ_S`;
* **`kappaS_weak_iff_gammaN_weak`**: strict (c) holds iff `γ_N` is homwise weak;
* **`stdLocUniversality_of_gammaN_weak`**.

Nothing uses the hammock or full-localization universal property.
-/

open CategoryTheory Simplicial Opposite SimplicialCategory

universe u

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.RigidificationFreePair

open StableAdams.GammaSpaceHomotopyTheory.RigidificationAdjunction StableAdams.GammaSpaceHomotopyTheory.InnerHornRigidification StableAdams.GammaSpaceHomotopyTheory.LocalizationPushoutModel StableAdams.GammaSpaceHomotopyTheory.PushoutModelStrictComparison
  StableAdams.GammaSpaceHomotopyTheory.DegreewiseStandardLocalization.StdLoc StableAdams.GammaSpaceHomotopyTheory.StandardLocalizationComparison.StdLocNat

variable (X : Cat.{u, u}) (W : MorphismProperty X) [W.IsMultiplicative]

/-- **`σ_N : S(𝔖 N C, 𝔖 N W) ⥤ S(C, W)`.** -/
abbrev sigmaN : EnrichedFunctor SSet.{u} (SCatM (markN X W)) (SC X W) :=
  sigmaM (markN X W) (markF_markN X W)

/-- **`σ_N` is homwise weak.** -/
theorem sigmaN_weak (a b : SCatM (markN X W)) :
    SSetW.IsWeakEquivalence ((sigmaN X W).map a b) :=
  sigmaM_weak_of_row (markN X W) (markF_markN X W) (markN_row X W) (markedSF_weak X W) a b

/-- **`γ_N : 𝔖 K_W ⥤ S(𝔖 N C, 𝔖 N W)`.** -/
abbrev gammaN : EnrichedFunctor SSet.{u} (RigS (KW X W)) (SCatM (markN X W)) :=
  gammaM (markN X W) (fun w => markN_eW w)

theorem gammaN_sigmaN :
    (gammaN X W).comp SSet.{u} (sigmaN X W) = AdjunctDwyerKanEquivalence.extS (kappaS X W) :=
  gammaM_sigmaM _ _ _

/-- **Strict (c) iff `γ_N` is homwise weak.** -/
theorem kappaS_weak_iff_gammaN_weak :
    (∀ a b : RigS (KW X W), SSetW.IsWeakEquivalence ((AdjunctDwyerKanEquivalence.extS (kappaS X W)).map a b)) ↔
      ∀ a b : RigS (KW X W), SSetW.IsWeakEquivalence ((gammaN X W).map a b) := by
  rw [← gammaN_sigmaN]
  exact ⟨fun h a b => SSetW.IsWeakEquivalence.of_comp_left (sigmaN_weak X W _ _) (h a b),
    fun h a b => (h a b).comp (sigmaN_weak X W _ _)⟩

theorem stdLocUniversality_of_gammaN_weak
    (h : ∀ a b : RigS (KW X W), SSetW.IsWeakEquivalence ((gammaN X W).map a b)) :
    HammockUniversalProperty.StdLocUniversality X W :=
  stdLocUniversality_of_kappaS_weak X W ((kappaS_weak_iff_gammaN_weak X W).2 h)

end StableAdams.GammaSpaceHomotopyTheory.RigidificationFreePair
