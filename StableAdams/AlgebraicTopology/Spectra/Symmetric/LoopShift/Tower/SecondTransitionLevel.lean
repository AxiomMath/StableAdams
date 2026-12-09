module

public import StableAdams.AlgebraicTopology.Spectra.Symmetric.LoopShift.Twist.BlockSwap
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The second tower transition `R(r_Z)` in twist coordinates

* **`Rr_Psi`**: `R(r_Z) ≫ Ψ Z = pre (ffi⁻¹ ≫ (λ₀' ▷ F_1C) ≫ λ)` (`pre_comp_eq`, `Ψ`): in the
  twist coordinates the transition `R Z ⟶ R (R Z)` is restriction along an explicit map
  `F_2(C ∧ C) ⟶ F_1C` (`wR`).
-/

open CategoryTheory MonoidalCategory MonoidalClosed Limits Opposite

noncomputable section

namespace StableAdams.ConnectiveComplexKTheory.SymStab.TowerLevel2

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymSp StableAdams.SectionedFibrationClassification.SymSp.ProjLevel StableAdams.SectionedFibrationClassification.SymStab
open StableAdams.ConnectiveComplexKTheory.SymStab

attribute [-instance] CategoryTheory.catToReflQuiver

local notation "C" => PointedSSet.circle

/-- The map `F_2(C ∧ C) ⟶ F_1C` along which `R(r_Z)` restricts. -/
abbrev wR : (freeSpectrum (1 + 1)).obj (C ⊗ C) ⟶ F1C :=
  TwistBlock.ffi.inv ≫ (lam0' ▷ F1C) ≫ (λ_ F1C).hom

/-- **The second transition in the twist coordinates.** -/
theorem Rr_Psi (Z : SymmetricSpectrum) :
    (ihom F1C).map (rMap Z) ≫ TwistBlock.Ψ Z = (pre wR).app Z := by
  rw [TwistBlock.Ψ, ← Category.assoc, pre_comp_eq, ← NatTrans.comp_app, ← pre_map]

end StableAdams.ConnectiveComplexKTheory.SymStab.TowerLevel2
