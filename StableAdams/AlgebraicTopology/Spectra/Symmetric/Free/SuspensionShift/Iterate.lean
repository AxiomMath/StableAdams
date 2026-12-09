module

public import StableAdams.AlgebraicTopology.Spectra.Symmetric.Free.SuspensionShift.SmashCofibrant
import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableEquivalence.TwoOutOfThree
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The stable shift `m − n`: `F_{m+k}(S^k ∧ K) ≃ F_m K`

* `sphK k K = S¹ ∧ (S¹ ∧ ⋯ (S¹ ∧ K))` (`k` circle factors), `sphK (k+1) K = S¹ ∧ sphK k K`.
* `lamKIter m k K : F_{m+k}(sphK k K) ⟶ F_m K`, the composite of the one-step shifts `lamK`.
* **`lamKIter_WOmega`**: every `lamKIter m k K` is a stable equivalence; in particular
  `F_{m+k}(S^k ∧ K)` and `F_m K` are stably equivalent, so the stable
  type of `F_a(S^b ∧ K)` depends only on `b − a`.
-/

open CategoryTheory MonoidalCategory

namespace StableAdams.ConnectiveComplexKTheory.SymStab

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymSp StableAdams.SectionedFibrationClassification.SymSp.ProjLevel StableAdams.SectionedFibrationClassification.SymStab

/-- `S^k ∧ K` as `k` iterated smashes with `S¹`. -/
noncomputable def sphK : ℕ → PointedSSet.{0} → PointedSSet.{0}
  | 0, K => K
  | k + 1, K => PointedSSet.circle ⊗ sphK k K

/-- The iterated stable shift `F_{m+k}(S^k ∧ K) ⟶ F_m K`. -/
noncomputable def lamKIter (m : ℕ) : (k : ℕ) → (K : PointedSSet.{0}) →
    ((freeSpectrum (m + k)).obj (sphK k K) ⟶ (freeSpectrum m).obj K)
  | 0, _ => 𝟙 _
  | k + 1, K => lamK (m + k) (sphK k K) ≫ lamKIter m k K

theorem lamKIter_WOmega (m : ℕ) : ∀ (k : ℕ) (K : PointedSSet.{0}), WOmega (lamKIter m k K)
  | 0, _ => WOmega.id _
  | k + 1, K => WOmega.comp_mem _ _ (lamK_WOmega (m + k) (sphK k K)) (lamKIter_WOmega m k K)

end StableAdams.ConnectiveComplexKTheory.SymStab
