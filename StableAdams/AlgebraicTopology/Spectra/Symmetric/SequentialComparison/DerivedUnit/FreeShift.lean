module

public import StableAdams.AlgebraicTopology.Spectra.Symmetric.SequentialComparison.DerivedUnit.InvertibleStructureMaps
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.SequentialComparison.DerivedUnit.SequentialColimit
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.Spectra.Symmetric.SequentialComparison.DerivedUnit.Truncation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Derived units along free shifts `F̃_{j+n}(C^{∧j} ∧ A) ≃ F̃_n A`

* `isIso_ι_f_of_isIso_σ_ge`: if the structure maps of `X` are invertible in degrees `≥ n`, then
  `X^[n] ⟶ X` is invertible in degrees `≥ n`;
* `isStableWeakEquivalence_freeToSelf_ge`: then `F̃_n X_n ⟶ X` is a stable weak equivalence
  (`isStableWeakEquivalence_freeTrunc` and eventual level isomorphisms);
* `isIso_σ_free_ge`: the free sequential spectrum `F̃_n A` has invertible structure maps in degrees `≥ n`;
* **`derivedUnit_free_add_iff`**: `DerivedUnit (F̃_{j+n}(C^{∧j} ∧ A)) ↔ DerivedUnit (F̃_n A)` for all
  `j, n, A` (`derivedUnit_congr`; both sides strictly cofibrant).
-/

open CategoryTheory Limits MorphismProperty

namespace StableAdams.ConnectiveComplexKTheory.SymStab.FreeShift

open StableAdams.GammaSpaceHomotopyTheory (Spectrum ptCircle PtSSet)
open StableAdams.SectionedFibrationClassification.SymSp StableAdams.SectionedFibrationClassification.SymSp.SeqFree StableAdams.SectionedFibrationClassification.SymStab
open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.ConnectiveComplexKTheory.SymStab.Trunc

/-- If `σ_m` is invertible for `m ≥ n`, then `X^[n] ⟶ X` is invertible in degrees `≥ n`. -/
theorem isIso_ι_f_of_isIso_σ_ge : ∀ (n : ℕ) (X : Spectrum.{0}), (∀ m, n ≤ m → IsIso (X.σ m)) →
    ∀ k, n ≤ k → IsIso ((ι n X).f k)
  | 0, X, h, k, _ => isIso_ι_zero_f X (fun m => h m (Nat.zero_le m)) k
  | n + 1, _, _, 0, hk => absurd hk (Nat.not_succ_le_zero n)
  | n + 1, X, h, k + 1, hk => by
      rw [ι_succ_f_succ]
      exact isIso_ι_f_of_isIso_σ_ge n (shift X) (fun m hm => h (m + 1) (Nat.succ_le_succ hm)) k
        (Nat.le_of_succ_le_succ hk)

/-- `F̃_n X_n ⟶ X` is a stable weak equivalence when `σ_m` is invertible for `m ≥ n`. -/
theorem isStableWeakEquivalence_freeToSelf_ge (n : ℕ) (X : Spectrum.{0})
    (h : ∀ m, n ≤ m → IsIso (X.σ m)) : Spectrum.IsStableWeakEquivalence (freeToSelf n X) :=
  (isStableWeakEquivalence_freeTrunc n X).comp
    (isStableWeakEquivalence_of_eventually _ n fun k hk => by
      have := isIso_ι_f_of_isIso_σ_ge n X h k hk
      exact StableAdams.GammaSpaceHomotopyTheory.SSetW.isWeakEquivalence_of_isIso _)

/-- `F̃_n A` has invertible structure maps in degrees `≥ n`. -/
theorem isIso_σ_free_ge (n : ℕ) (A : PtSSet.{0}) (m : ℕ) (hm : n ≤ m) :
    IsIso (((seqFreeSpectrum n).obj A).σ m) := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + n := ⟨m - n, by omega⟩
  obtain ⟨h, e⟩ := seqFreeSpectrum_σ_add A k n
  rw [e]
  infer_instance

lemma free_cof (n : ℕ) (A : PtSSet.{0}) :
    Spectrum.IsStrictCofibration (initial.to ((seqFreeSpectrum n).obj A)) :=
  isStrictCofibration_initial_of_fromZero _ (isStrictCofibration_free n A)

/-- **The derived unit at `F̃_{j+n}(C^{∧j} ∧ A)` is equivalent to the derived unit at `F̃_n A`.** -/
theorem derivedUnit_free_add_iff (j n : ℕ) (A : PtSSet.{0}) :
    UnitAsm.DerivedUnit ((seqFreeSpectrum (j + n)).obj (suspLevel A j)) ↔
      UnitAsm.DerivedUnit ((seqFreeSpectrum n).obj A) := by
  have h := UnitAsm.derivedUnit_congr (freeToSelf (j + n) ((seqFreeSpectrum n).obj A))
    (free_cof (j + n) _) (free_cof n A)
    (isStableWeakEquivalence_freeToSelf_ge (j + n) _ fun m hm =>
      isIso_σ_free_ge n A m (le_trans (Nat.le_add_left n j) hm))
  rwa [seqFreeSpectrum_level_add A j n] at h

end StableAdams.ConnectiveComplexKTheory.SymStab.FreeShift
