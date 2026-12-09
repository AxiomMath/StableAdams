module

public import Mathlib.Data.Nat.Notation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Equality in a fibre of a sigma type

`sigma_val_eq`: for `F : ℕ → Type`, two elements `x y : F k` whose images `⟨k, x⟩` and `⟨k, y⟩`
in `Σ k, F k` are equal to the same element are equal.
-/

open CategoryTheory Opposite

noncomputable section

namespace StableAdams.SectionedFibrationClassification.FracQ

theorem sigma_val_eq {F : ℕ → Type} {k : ℕ} {x y : F k} {z : Σ k, F k} (hx : (⟨k, x⟩ : Σ k, F k) = z)
    (hy : (⟨k, y⟩ : Σ k, F k) = z) : x = y :=
  eq_of_heq (Sigma.mk.inj_iff.1 (hx.trans hy.symm)).2

end StableAdams.SectionedFibrationClassification.FracQ
