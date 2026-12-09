module

public import StableAdams.AlgebraicTopology.Quasicategory.Localization.PushoutModel.ReductionToTop
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.Quasicategory.Localization.PushoutModel.SubcomplexPushout
import StableAdams.AlgebraicTopology.Quasicategory.Localization.PushoutModel.ReductionToInclusion
import StableAdams.AlgebraicTopology.Quasicategory.Rigidification.RelativeLocalization.TwoPairComparison
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# (2a) from the total localization along `liftW`

For `X : Cat.{u, u}` and `W` multiplicative, the square `iW : N W ⟶ N C`, `liftW : N W ⟶ L'`,
`kIn : N C ⟶ K_W`, `iL : L' ⟶ K_W` matches the cells of the two pairs:

* `kw_hpb`: a simplex of `N C` whose image lies in `L'` comes from `N W` (`kIn_mem_LW`);
* `kw_hcov`: a simplex of `K_W` outside `L'` comes from `N C` (`kw_cases`).

The two-pair cube comparison (`sMap_sq_weak`) gives:

* **`skIn_weak_of_star`**: (2a) from (⋆), the homwise weakness of the total localization
  `T(liftW) : S(𝔖 N W, all) ⥤ S(𝔖 L', all)` (`tLiftW`);
* **`stdLocUniversality_of_star`**: `HammockUniversalProperty.StdLocUniversality X W` from (⋆).
-/

open CategoryTheory Limits Opposite

universe u

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.TwoPairCubeComparison

open StableAdams.GammaSpaceHomotopyTheory.LocalizationPushoutModel StableAdams.GammaSpaceHomotopyTheory.PushoutModelStrictComparison StableAdams.GammaSpaceHomotopyTheory.RigidificationFreePair StableAdams.GammaSpaceHomotopyTheory.PushoutModelSubcomplex
  StableAdams.GammaSpaceHomotopyTheory.DegreewiseStandardLocalization.StdLoc

variable (X : Cat.{u, u}) (W : MorphismProperty X) [W.IsMultiplicative]

/-- A simplex of `N C` whose image lies in `L'` comes from `N W`. -/
lemma kw_hpb (n : ℕ) (τ : (nerve X).obj (op (SimplexCategory.mk n)))
    (h : ∃ τ' : (LW X W : SSet.{u}).obj (op (SimplexCategory.mk n)),
      (iL X W).app _ τ' = (kIn X W).app _ τ) :
    ∃ τ'' : (nerve (WC X W)).obj (op (SimplexCategory.mk n)), (iW X W).app _ τ'' = τ := by
  obtain ⟨τ', hτ'⟩ := h
  have hmem : (kIn X W).app _ τ ∈ (LW X W).obj (op (SimplexCategory.mk n)) := hτ' ▸ τ'.2
  exact TotalMarkingReduction.kIn_mem_LW X W τ hmem

/-- A simplex of `K_W` outside `L'` comes from `N C`. -/
lemma kw_hcov (n : ℕ) (σ : (KW X W).obj (op (SimplexCategory.mk n)))
    (h : ¬ ∃ τ' : (LW X W : SSet.{u}).obj (op (SimplexCategory.mk n)), (iL X W).app _ τ' = σ) :
    ∃ τ : (nerve X).obj (op (SimplexCategory.mk n)), (kIn X W).app _ τ = σ := by
  rcases kw_cases σ with h1 | ⟨w, y, hy⟩
  · exact h1
  · exact (h ⟨⟨σ, Or.inr ⟨w, y, hy⟩⟩, rfl⟩).elim

/-- **(2a) from (⋆)**: if the total localization `T(liftW) : S(𝔖 N W, all) ⥤ S(𝔖 L', all)` is
homwise weak, then `S(𝔖 kIn) : S(𝔖 N C, 𝔖 N W) ⥤ S(𝔖 K_W, 𝔖 L')` is homwise weak. -/
theorem skIn_weak_of_star
    (hstar : ∀ a b : SCatM (TotalMarkingReduction.tot (nerve (WC X W))),
      SSetW.IsWeakEquivalence ((TotalMarkingReduction.tLiftW X W).map a b))
    (a b : SCatM (markN X W)) : SSetW.IsWeakEquivalence ((skIn X W).map a b) :=
  sMap_sq_weak (iW_surj0 X W) (lw_surj0 X W) (liftW X W) (liftW_iL X W).symm (kw_hpb X W)
    (kw_hcov X W) hstar a b

/-- **`StdLocUniversality X W` from (⋆).** -/
theorem stdLocUniversality_of_star
    (hstar : ∀ a b : SCatM (TotalMarkingReduction.tot (nerve (WC X W))),
      SSetW.IsWeakEquivalence ((TotalMarkingReduction.tLiftW X W).map a b)) :
    HammockUniversalProperty.StdLocUniversality X W :=
  RigidificationCubeFiltration.stdLocUniversality_of_2a X W (skIn_weak_of_star X W hstar)

end StableAdams.GammaSpaceHomotopyTheory.TwoPairCubeComparison
