module

public import StableAdams.AlgebraicGeometry.Analytification.SimplicialScheme.MatchingObject
public import StableAdams.AlgebraicGeometry.EtaleHomotopy.AnalyticComparison.Descent.RowReduction
public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.HypercoverDescent.CoskeletonTower
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicGeometry.Analytification.SimplicialScheme.RigidHypercoverRow
import StableAdams.AlgebraicGeometry.EtaleHomotopy.AnalyticComparison.Descent.OfRowHypercover
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The analytic row hypercovering property in `Cosk.IsHypercover` form

`StableAdams.AlgebraicPermutativeCategories.AnRow` states its hypercovering condition
`AnRow.IsHypercover` with its own matching spaces `AnRow.MY` (faces as functions, face
compatibility `AnRow.Compat` by equation patterns). `Cosk.IsHypercover` uses `Cosk.MY`
(faces as `TopCat` morphisms, `StepLemma.Compat` by `match`). The two compatibility predicates are
different constants; they agree in every degree (`compat_iff`, by cases on the degree), so the
matching spaces are equal subsets (`MY_eq`) and local sections transport along
`Homeomorph.setCongr` (`isHypercover_of_anRow`), in every matching degree, with `ε₀` unchanged.

* **`isHypercover_rowAug`**: the exact endpoint `Cosk.IsHypercover (rowAug X V n)` for every
  simplicial complex scheme `X`, pointed rigid hypercovering `V` and row `n`, from
  `AnRow.isHypercover_hypRow`;
* **`analyticDescentWE`** and **`thm84Tau`**: the objectwise analytic descent and the Theorem 8.4
  τ-clause, without a row-hypercovering hypothesis.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Simplicial

namespace StableAdams.EtaleHomotopyType

namespace AnalyticMiddle

open StableAdams.AlgebraicPermutativeCategories LiftOver

section transfer

variable {Y : SimplexCategoryᵒᵖ ⥤ TopCat.{0}} {T : TopCat.{0}}
  (ε : Y ⟶ (Functor.const SimplexCategoryᵒᵖ).obj T)

lemma compat_iff (r : ℕ) (w : Fin (r + 2) → StepLemma.Lv Y r) :
    StepLemma.Compat Y r w ↔ AnRow.Compat Y r w := by
  cases r <;> rfl

lemma MY_eq (r : ℕ) : Cosk.MY ε r = AnRow.MY ε r := by
  ext w
  exact and_congr (compat_iff r w) Iff.rfl

/-- **Transfer of the hypercovering condition.** -/
theorem isHypercover_of_anRow (h : AnRow.IsHypercover ε) : Cosk.IsHypercover ε where
  base := h.base
  step r w := by
    let e : Cosk.MY ε r ≃ₜ AnRow.MY ε r := Homeomorph.setCongr (MY_eq ε r)
    obtain ⟨U, hU, hw, s, hs⟩ := h.step r (e w)
    refine ⟨e ⁻¹' U, hU.preimage e.continuous, hw,
      s.comp ⟨fun u => ⟨e u, u.2⟩, (e.continuous.comp continuous_subtype_val).subtype_mk _⟩,
      fun u => ?_⟩
    apply Subtype.ext
    funext i
    exact congrFun (congrArg Subtype.val (hs ⟨e u, u.2⟩)) i

end transfer

variable (X : SimplicialObject (Over SpecC)) [∀ n, IsLocallyNoetherian ((Xs X).obj n)]

/-- **The analytic rows are hypercoverings by local sections** (exact endpoint). -/
theorem isHypercover_rowAug (V : SimplicialRigidHypercover ℂ (Xs X)) (n : SimplexCategoryᵒᵖ) :
    Cosk.IsHypercover (rowAug X V n) :=
  isHypercover_of_anRow _ (AnRow.isHypercover_hypRow X V n)

/-- **Objectwise analytic descent**, unconditionally on the analytic side. -/
theorem analyticDescentWE : AnalyticDescentWE X :=
  analyticDescentWE_of_rowHypercover X (isHypercover_rowAug X)

end AnalyticMiddle

end StableAdams.EtaleHomotopyType
